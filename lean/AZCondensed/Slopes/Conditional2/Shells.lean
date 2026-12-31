module

public import AZCondensed.Slopes.Conditional2.ShellAlgebra
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import AZCondensed.Slopes.Conditional2.Geometry
import AZCondensed.Slopes.Conditional2.Readout
import AZCondensed.Slopes.Conditional2.ShellEstimates
import AZCondensed.Model.Law.Completion
import AZCondensed.Fresh.AppShell.OneShell
import AZCondensed.Maximal.Order.Small
import Mathlib.Analysis.SpecificLimits.Basic
import AZCondensed.Prelim.Cubes.Geometry
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # The centred shell expansion and its summed moments -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Slopes

variable {d : ℕ} [NeZero d]

variable (fresh_tensor_eq_sum_one_shell_tensor : ∀ (M : ABKModel d) (z : Vec d) (m : ℤ) (g : ℕ) (ω : ℤ → ShellField d),
      (freshTensor M z m g ω =ᵐ[volume.restrict (cube z m)]
        (fun x ↦ (sigmaBar M (m - g))⁻¹ •
          ∑ k ∈ Finset.Ioc (m - (g : ℤ)) m, oneShellTensor z m (ω k) x)) ∧
      Continuous (freshTensorAt M z m g ω) ∧
      (∀ᵐ x ∂volume.restrict (cube z m),
        ∀ hx : x ∈ cube z m, freshTensorAt M z m g ω ⟨x, hx⟩ = freshTensor M z m g ω x) ∧
      (∀ x : cube z m, freshTensorAt M z m g ω x =
        (sigmaBar M (m - g))⁻¹ •
          ∑ k ∈ Finset.Ioc (m - (g : ℤ)) m, oneShellTensorAt z m (ω k) x))

private theorem centered_shell_readout
    (M : ABKModel d) (r : ℤ) {z y : Vec d} {m c : ℤ}
    (hV : cube y c ⊆ cube z m)
    (hcont : ∀ j : ShellField d, Continuous (oneShellTensorAt z m j) ∧
      (∀ᵐ x ∂volume.restrict (cube z m),
        ∀ hx : x ∈ cube z m, oneShellTensorAt z m j ⟨x, hx⟩ = oneShellTensor z m j x))
    (hpoint : ∀ x : cube z m, Measurable (fun j : ShellField d ↦ oneShellTensorAt z m j x) ∧
      Integrable (fun ω : ℤ → ShellField d ↦ oneShellTensorAt z m (ω r) x) M.P.toMeasure ∧
      (∫ ω : ℤ → ShellField d, oneShellTensorAt z m (ω r) x ∂M.P.toMeasure) = 0)
    {w : Vec d → ℝ} (hw : Measurable w) (h₀ : ∀ x ∈ cube y c, 0 ≤ w x)
    (h₁ : volumeAverage (cube y c) w = 1)
    {B : ℝ≥0∞} (hB : B < ⊤)
    (hb : ∀ x : cube y c, eLpNorm (fun ω : ℤ → ShellField d ↦
      matrixOperatorNorm (oneShellTensorAt z m (ω r) ⟨x.1, hV x.2⟩)) 1 M.P.toMeasure ≤ B)
    (i j : Fin d) :
    let T := fun s : ShellField d ↦ volumeAverage (cube y c) (fun x ↦ w x * oneShellTensor z m s x i j)
    Measurable T ∧ Integrable (fun ω : ℤ → ShellField d ↦ T (ω r)) M.P.toMeasure ∧
      (∫ ω : ℤ → ShellField d, T (ω r) ∂M.P.toMeasure) = 0 := by
  intro T
  let V := cube y c
  let ν := weightedCubeMeasure y c w
  let : IsProbabilityMeasure ν := weightedCubeMeasure_isProbabilityMeasure y c hw h₀ h₁
  let F (a : ShellField d × V) := oneShellTensorAt z m a.1 ⟨a.2.1, hV a.2.2⟩ i j
  have hF : Measurable F :=
    measurable_oneShellTensorAt_readout (fun s ↦ (hcont s).1) (fun x ↦ (hpoint x).1) hV i j
  have he (s : ShellField d) : T s = ∫ x, F (s, x) ∂ν :=
    (oneShellTensor_entry_weighted_integral hV s (hcont s).2 hw h₀ i j).symm
  rw [funext he]
  refine ⟨hF.stronglyMeasurable.integral_prod_right'.measurable, ?_⟩
  let G (a : (ℤ → ShellField d) × V) := F (a.1 r, a.2)
  have hG : Measurable G := hF.comp
    (((ShellField.measurable_shellCoordinate r).comp measurable_fst).prodMk measurable_snd)
  refine integral_spatialAverage_eq_zero M.P.toMeasure ν hG hB (fun x ↦ ?_) (fun x ↦ ?_)
  · refine (eLpNorm_mono_real (hG.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (fun ω ↦ ?_)).trans (hb x)
    exact abs_entry_le_matrixOperatorNorm (oneShellTensorAt z m (ω r) ⟨x.1, hV x.2⟩) i j
  · obtain ⟨_, hi, he'⟩ := hpoint ⟨x.1, hV x.2⟩
    let X (ω : ℤ → ShellField d) : Fin d → Fin d → ℝ :=
      oneShellTensorAt z m (ω r) ⟨x.1, hV x.2⟩
    have hXi (k : Fin d) : Integrable (fun ω ↦ X ω k) M.P.toMeasure := hi.eval k
    calc
      _ = (∫ ω, X ω i ∂M.P.toMeasure) j :=
        (eval_integral (f := fun ω ↦ X ω i) (fun l ↦ (hXi i).eval l) j).symm
      _ = (∫ ω, X ω ∂M.P.toMeasure) i j :=
        congrFun (eval_integral (f := X) hXi i).symm j
      _ = 0 := congrFun (congrFun he' i) j

include fresh_tensor_eq_sum_one_shell_tensor in
/-- Proposition 8.2 (shell decomposition). The linear slope is the sum of the explicit
weighted-average matrices.
Each term is measurable in its single shell and is centred. -/
theorem linearSlope_shell_decomposition_of_inputs
    (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    {m L c : ℤ} (hc : c < L) (hL : L < m) (z z' : Vec d)
    (hz : z ∈ cube 0 (m - 2)) (hz' : z' ∈ cube z (L - 2)) :
    (∀ ω, twoLevelSigmaLin M m L c z z' ω =
      ∑ r ∈ Finset.Ioc c m, linearSlopeShell M m L c z z' r (ω r)) ∧
    ∀ r ∈ Finset.Ioc c m,
      Measurable (linearSlopeShell M m L c z z' r) ∧
      Integrable (fun ω : ℤ → ShellField d ↦ linearSlopeShell M m L c z z' r (ω r)) M.P.toMeasure ∧
      (∫ ω : ℤ → ShellField d, linearSlopeShell M m L c z z' r (ω r) ∂M.P.toMeasure) = 0 := by
  have hW (x : Vec d) (hx : x ∈ cube z L) := slope_subcube_interior hz hL hx
  have hV (x : Vec d) (hx : x ∈ cube z' c) := slope_subcube_interior hz' hc hx
  refine ⟨twoLevelSigmaLin_eq_sum_linearSlopeShell_of_inputs fresh_tensor_eq_sum_one_shell_tensor
    M hc.le hL.le z z' (fun x hx ↦ (hW x hx).1) (fun x hx ↦ (hV x hx).1), ?_⟩
  obtain ⟨K, _, H⟩ := one_shell_tensor_spec (d := d)
  intro r hr
  have hrm := (Finset.mem_Ioc.1 hr).2
  have hsample (x b : Vec d) (j l : ℤ) (hrl : r ≤ l)
      (hx : ∀ u ∈ cube x j, u ∈ cube b l ∧
        ∀ a ∈ frontier (cube b l), (3 : ℝ) ^ l / 4 ≤ vecNorm (u - a))
      (w : Vec d → ℝ) (hw : Measurable w) (h₀ : ∀ u ∈ cube x j, 0 ≤ w u)
      (h₁ : volumeAverage (cube x j) w = 1) (i k : Fin d) :
      let T := fun s : ShellField d ↦ volumeAverage (cube x j) (fun u ↦ w u * oneShellTensor b l s u i k)
      Measurable T ∧ Integrable (fun ω : ℤ → ShellField d ↦ T (ω r)) M.P.toMeasure ∧
        (∫ ω : ℤ → ShellField d, T (ω r) ∂M.P.toMeasure) = 0 := by
    have H' := H γ cstar M hM hR b l r hrl
    refine centered_shell_readout M r (fun u hu ↦ (hx u hu).1) H'.1 H'.2.1 hw h₀ h₁
      (B := ENNReal.ofReal (K * Real.sqrt 1 * (3 : ℝ) ^ (γ * (r : ℝ)))) ENNReal.ofReal_lt_top
      (fun u ↦ ?_) i k
    simpa only [ENNReal.ofReal_one] using H'.2.2.2.2.1
      ⟨u.1, (hx u.1 u.2).1⟩ (hx u.1 u.2).2 1 le_rfl
  have hA (i j : Fin d) := hsample z' 0 c m hrm (fun x hx ↦ hW x (hV x hx).1)
    (affineFitWeight z' c i) (affineFitWeight_measurable z' c i)
    (fun x hx ↦ ((affineFitWeight_normalized z' c i).1 x hx).1)
    (affineFitWeight_normalized z' c i).2.2 i j
  have hentry (i j : Fin d) :
      Measurable (fun s : ShellField d ↦ linearSlopeShell M m L c z z' r s i j) ∧
      Integrable (fun ω : ℤ → ShellField d ↦ linearSlopeShell M m L c z z' r (ω r) i j) M.P.toMeasure ∧
      (∫ ω : ℤ → ShellField d, linearSlopeShell M m L c z z' r (ω r) i j ∂M.P.toMeasure) = 0 := by
    let a := (sigmaBar M c)⁻¹
    let b := (sigmaBar M L)⁻¹
    obtain ⟨hAm, hAi, hAc⟩ := hA i j
    by_cases hrL : r ≤ L
    · obtain ⟨hBm, hBi, hBc⟩ := hsample z' z c L hrL hV (affineFitWeight z' c i)
        (affineFitWeight_measurable z' c i)
        (fun x hx ↦ ((affineFitWeight_normalized z' c i).1 x hx).1)
        (affineFitWeight_normalized z' c i).2.2 i j
      let F (s : ShellField d) := affineFitAverage z' c (oneShellTensor 0 m s) i j
      let G (s : ShellField d) := affineFitAverage z' c (oneShellTensor z L s) i j
      have he (s : ShellField d) : linearSlopeShell M m L c z z' r s i j = a * (F s - G s) := by
        rw [linearSlopeShell, ite_eq_left hrL]
        let w := affineFitWeight z' c i
        change a * volumeAverage (cube z' c) (fun x ↦ w x *
          (oneShellTensor 0 m s x i j - oneShellTensor z L s x i j)) = _
        dsimp only [F, G, affineFitAverage]
        simp only [volumeAverage, mul_sub]
        have hFi := integrableOn_affineFitWeight_mul (i := i)
          ((oneShellTensor_entry_integrableOn 0 m s i j).mono_set (fun x hx ↦ (hW x (hV x hx).1).1))
        have hGi := integrableOn_affineFitWeight_mul (i := i)
          ((oneShellTensor_entry_integrableOn z L s i j).mono_set (fun x hx ↦ (hV x hx).1))
        rw [integral_sub hFi hGi, mul_sub, mul_sub]
      change Measurable F at hAm
      change Measurable G at hBm
      change Integrable (fun ω : ℤ → ShellField d ↦ F (ω r)) _ at hAi
      change Integrable (fun ω : ℤ → ShellField d ↦ G (ω r)) _ at hBi
      change (∫ ω : ℤ → ShellField d, F (ω r) ∂M.P.toMeasure) = 0 at hAc
      change (∫ ω : ℤ → ShellField d, G (ω r) ∂M.P.toMeasure) = 0 at hBc
      simp_rw [he]
      refine ⟨measurable_const.mul (hAm.sub hBm), (hAi.sub hBi).const_mul a, ?_⟩
      rw [integral_const_mul, integral_sub hAi hBi, hAc, hBc, sub_zero, mul_zero]
    · have hU (x : Vec d) (hx : x ∈ cube z (L - 2)) :=
        slope_subcube_interior hz (show L - 2 < m by omega) hx
      have hmass : volumeAverage (cube z (L - 2)) (fun _ ↦ 1) = 1 := by
        rw [volumeAverage, integral_const, smul_eq_mul, mul_one, measureReal_def,
          Measure.restrict_apply_univ, inv_mul_cancel₀]
        rw [Prelim.volume_cube_toReal]
        positivity
      have hB := hsample z 0 (L - 2) m hrm hU (fun _ ↦ 1) measurable_const
        (fun _ _ ↦ zero_le_one) hmass i j
      dsimp only at hB
      simp only [one_mul] at hB
      obtain ⟨hBm, hBi, hBc⟩ := hB
      let F (s : ShellField d) := affineFitAverage z' c (oneShellTensor 0 m s) i j
      let G (s : ShellField d) := volumeAverageMat (cube z (L - 2)) (oneShellTensor 0 m s) i j
      have he (s : ShellField d) : linearSlopeShell M m L c z z' r s i j = a * F s - b * G s := by
        rw [linearSlopeShell, ite_eq_right hrL]
        rfl
      change Integrable (fun ω : ℤ → ShellField d ↦ F (ω r)) _ at hAi
      change Integrable (fun ω : ℤ → ShellField d ↦ G (ω r)) _ at hBi
      change (∫ ω : ℤ → ShellField d, F (ω r) ∂M.P.toMeasure) = 0 at hAc
      change (∫ ω : ℤ → ShellField d, G (ω r) ∂M.P.toMeasure) = 0 at hBc
      simp_rw [he]
      refine ⟨(measurable_const.mul hAm).sub (measurable_const.mul hBm),
        (hAi.const_mul a).sub (hBi.const_mul b), ?_⟩
      rw [integral_sub (hAi.const_mul a) (hBi.const_mul b),
        integral_const_mul, integral_const_mul, hAc, hBc, mul_zero, mul_zero, sub_zero]
  let X (ω : ℤ → ShellField d) : Fin d → Fin d → ℝ := linearSlopeShell M m L c z z' r (ω r)
  have hXi (i : Fin d) : Integrable (fun ω ↦ X ω i) M.P.toMeasure :=
    Integrable.of_eval fun j ↦ (hentry i j).2.1
  refine ⟨measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ (hentry i j).1,
    Integrable.of_eval hXi, ?_⟩
  ext i j
  change (∫ ω, X ω ∂M.P.toMeasure) i j = 0
  calc
    _ = (∫ ω, X ω i ∂M.P.toMeasure) j := congrFun (eval_integral (f := X) hXi i) j
    _ = (∫ ω, X ω i j ∂M.P.toMeasure) :=
      eval_integral (f := fun ω ↦ X ω i) (fun l ↦ (hXi i).eval l) j
    _ = 0 := (hentry i j).2.2

private theorem slope_geometric_sum {s : Finset ℤ} {f : ℤ → ℤ}
    (h₀ : ∀ r ∈ s, 0 ≤ f r) (hf : Set.InjOn f s) :
    ∑ r ∈ s, (3 : ℝ) ^ (-f r) ≤ 3 / 2 := by
  classical
  have hfn : Set.InjOn (fun r ↦ (f r).toNat) s := by
    intro x hx y hy he
    apply hf hx hy
    change (f x).toNat = (f y).toNat at he
    have H := h₀ x hx
    have H' := h₀ y hy
    omega
  calc
    _ = ∑ r ∈ s, (1 / (3 : ℝ)) ^ (f r).toNat := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [zpow_neg, ← Int.toNat_of_nonneg (h₀ r hr), zpow_natCast, one_div, inv_pow]
      simp only [Int.toNat_natCast]
    _ = ∑ i ∈ s.image (fun r ↦ (f r).toNat), (1 / (3 : ℝ)) ^ i :=
      (Finset.sum_image hfn).symm
    _ ≤ ∑' i : ℕ, (1 / (3 : ℝ)) ^ i :=
      Summable.sum_le_tsum _ (fun _ _ ↦ by positivity) (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    _ = _ := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

include fresh_tensor_eq_sum_one_shell_tensor in
/-- Proposition 8.2 (linear moments). Summing the two shell ranges gives the linear moment bound
uniformly over all orders at least one, for the fixed dimensional scale separation. -/
theorem linearSlope_shell_moments_of_inputs (hd : 2 ≤ d) (J : ℕ) (hJ : 64 ≤ J)
    (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C > 0, ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (m L c : ℤ), blockLength γ ≤ m - L →
      (J : ℤ) * blockLength γ ≤ L - c → m - c ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ (z z' : Vec d), z ∈ cube 0 (m - 2) → z' ∈ cube z (L - 2) →
    (∀ ω, twoLevelSigmaLin M m L c z z' ω =
      ∑ r ∈ Finset.Ioc c m, linearSlopeShell M m L c z z' r (ω r)) ∧
    (∀ r ∈ Finset.Ioc c m,
      Measurable (linearSlopeShell M m L c z z' r) ∧
      Integrable (fun ω : ℤ → ShellField d ↦ linearSlopeShell M m L c z z' r (ω r)) M.P.toMeasure ∧
      (∫ ω : ℤ → ShellField d, linearSlopeShell M m L c z z' r (ω r) ∂M.P.toMeasure) = 0) ∧
    ∀ q : ℝ, 1 ≤ q →
      (∑ r ∈ Finset.Ioc c m, eLpNorm (fun ω : ℤ → ShellField d ↦
        matrixOperatorNorm (linearSlopeShell M m L c z z' r (ω r))) (ENNReal.ofReal q) M.P.toMeasure) ≤
          ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  obtain ⟨K, hK, H⟩ := eLpNorm_linearSlopeShell_lower_le hd cstar hcstar
  obtain ⟨C₁, hC₁, δ₁, hδ₁, hδ₁', H₁⟩ := H J hJ
  obtain ⟨D, hD, C₂, hC₂, δ₂, hδ₂, _, H₂⟩ := eLpNorm_linearSlopeShell_upper_le hd J hJ cstar hcstar
  obtain ⟨δ, hδ, Hδ⟩ := Maximal.order_small_bounds 1 zero_lt_one
  let C₀ := max C₁ C₂
  have hC₀ : max 256 (3 * (J : ℝ)) ≤ C₀ := hC₁.trans (le_max_left ..)
  have hc₁ : 0 < C₁ := zero_lt_one.trans_le ((by norm_num : (1 : ℝ) ≤ 256).trans
    ((le_max_left _ _).trans hC₁))
  have hc₂ : 0 < C₂ := zero_lt_one.trans_le ((by norm_num : (1 : ℝ) ≤ 256).trans
    ((le_max_left _ _).trans hC₂))
  have hc₀ : 0 < C₀ := hc₁.trans_le (le_max_left ..)
  let γ₀ := min (min δ₁ δ₂) (min (min δ (1 / 4)) C₀⁻¹)
  let C := K * (3 / 2) + D * (3 / 2 + 3 * (J : ℝ))
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, C₀, hC₀, γ₀,
    lt_min (lt_min hδ₁ hδ₂) (lt_min (lt_min hδ (by norm_num)) (inv_pos.mpr hc₀)),
    (min_le_right ..).trans (min_le_right ..), ?_⟩
  intro γ hγ hγmax p hp hpγ M hM hR m L c hML hLc hmc z z' hz hz'
  have hgδ : γ ≤ min δ (1 / 4) := hγmax.trans ((min_le_right ..).trans (min_le_left ..))
  have hγ4 : γ ≤ 1 / 4 := hgδ.trans (min_le_right ..)
  have hh : 0 < blockLength γ := Int.ceil_pos.2
    (mul_pos (by norm_num) (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith)).ne))
  have hh₁ : (1 : ℝ) ≤ blockLength γ := by exact_mod_cast (show (1 : ℤ) ≤ blockLength γ by omega)
  have hJh : 0 < (J : ℤ) * blockLength γ := mul_pos (by omega) hh
  have hcL : c < L := by omega
  have hLm : L < m := by omega
  obtain ⟨he, hcent⟩ := linearSlope_shell_decomposition_of_inputs fresh_tensor_eq_sum_one_shell_tensor M hM hR hcL hLm z z' hz hz'
  refine ⟨he, hcent, ?_⟩
  intro q hq
  have hph : 0 < γ * (blockLength γ : ℝ) := mul_pos hγ (Int.cast_pos.2 hh)
  have hpmax : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hph.le, ← Real.sqrt_eq_rpow,
      ← one_div, le_div_iff₀ (Real.sqrt_pos.2 hph)]
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, Real.sq_sqrt hph.le, ← mul_assoc, one_pow]
    exact hpγ.trans (inv_le_one_of_one_le₀
      ((by norm_num : (1 : ℝ) ≤ 256).trans ((le_max_left _ _).trans hC₀)))
  have hb := (Hδ γ hγ hgδ p hp hpmax).2
  have hsmall : (blockLength γ : ℝ) ^ 2 * Real.sqrt γ ≤ 1 := by
    have hs : (blockLength γ : ℝ) ^ 2 ≤ (blockLength γ : ℝ) ^ 4 :=
      pow_le_pow_right₀ hh₁ (by norm_num)
    have ht : Real.sqrt γ ≤ Real.sqrt (p * γ) := Real.sqrt_le_sqrt (by nlinarith only [hp, hγ.le])
    exact (mul_le_mul hs ht (Real.sqrt_nonneg _) (by positivity)).trans hb
  let t (r : ℤ) := eLpNorm (fun ω : ℤ → ShellField d ↦
    matrixOperatorNorm (linearSlopeShell M m L c z z' r (ω r))) (ENNReal.ofReal q) M.P.toMeasure
  let F (r : ℤ) := (3 : ℝ) ^ (-(d : ℝ) * ((L : ℝ) - r) / 2)
  let G (r : ℤ) := (3 : ℝ) ^ (L - r) + Real.sqrt γ * (blockLength γ : ℝ)
  let E := Real.sqrt (q * γ)
  have hF : ∑ r ∈ Finset.Ioc c L, F r ≤ 3 / 2 := by
    refine (Finset.sum_le_sum (g := fun r ↦ (3 : ℝ) ^ (-(L - r))) (fun r hr ↦ ?_)).trans
      (slope_geometric_sum (f := fun r ↦ L - r) (fun r hr ↦ sub_nonneg.2 (Finset.mem_Ioc.1 hr).2)
        (fun x _ y _ h ↦ by change L - x = L - y at h; omega))
    rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_sub]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hr' : (r : ℝ) ≤ L := by exact_mod_cast (Finset.mem_Ioc.1 hr).2
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith only [mul_nonneg (sub_nonneg.2 hd') (sub_nonneg.2 hr')]
  have hG : ∑ r ∈ Finset.Ioc L m, G r ≤ 3 / 2 + 3 * (J : ℝ) := by
    dsimp only [G]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Int.card_Ioc]
    have hcard : ((m - L).toNat : ℝ) ≤ 3 * (J : ℝ) * (blockLength γ : ℝ) := by
      exact_mod_cast (show ((m - L).toNat : ℤ) ≤ 3 * (J : ℤ) * blockLength γ by omega)
    have he' (r : ℤ) : (3 : ℝ) ^ (L - r) = 3 ^ (-(r - L)) := by congr 1; omega
    simp_rw [he']
    apply add_le_add (slope_geometric_sum (f := fun r ↦ r - L)
      (fun r hr ↦ sub_nonneg.2 (Finset.mem_Ioc.1 hr).1.le)
      (fun x _ y _ h ↦ by change x - L = y - L at h; omega))
    calc
      _ ≤ (3 * (J : ℝ) * blockLength γ) * (Real.sqrt γ * blockLength γ) := by gcongr
      _ = (3 * (J : ℝ)) * ((blockLength γ : ℝ) ^ 2 * Real.sqrt γ) := by ring
      _ ≤ (3 * (J : ℝ)) * 1 := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = _ := mul_one _
  have h₁ (r : ℤ) (hr : r ∈ Finset.Ioc c L) : t r ≤ ENNReal.ofReal (K * E * F r) :=
    (H₁ γ hγ (hγmax.trans ((min_le_left ..).trans (min_le_left ..))) p hp
      (hpγ.trans (inv_anti₀ hc₁ (le_max_left ..))) M hM hR m L c hML hLc hmc z z' hz hz'
      r (Finset.mem_Ioc.1 hr).1 (Finset.mem_Ioc.1 hr).2 q hq).2
  have h₂ (r : ℤ) (hr : r ∈ Finset.Ioc L m) : t r ≤ ENNReal.ofReal (D * E * G r) :=
    (H₂ γ hγ (hγmax.trans ((min_le_left ..).trans (min_le_right ..))) p hp
      (hpγ.trans (inv_anti₀ hc₂ (le_max_right ..))) M hM hR m L c hML hLc hmc z z' hz hz'
      r (Finset.mem_Ioc.1 hr).1 (Finset.mem_Ioc.1 hr).2 q hq).2
  change ∑ r ∈ Finset.Ioc c m, t r ≤ ENNReal.ofReal (C * E)
  rw [← Finset.Ioc_union_Ioc_eq_Ioc hcL.le hLm.le, Finset.sum_union (by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_Ioc]
    omega)]
  refine (add_le_add (Finset.sum_le_sum h₁) (Finset.sum_le_sum h₂)).trans ?_
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hF₀ (r : ℤ) : 0 ≤ F r := by dsimp only [F]; positivity
  have hG₀ (r : ℤ) : 0 ≤ G r := by dsimp only [G]; positivity
  rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ mul_nonneg (mul_nonneg hK.le hE) (hF₀ r)),
    ← ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ mul_nonneg (mul_nonneg hD.le hE) (hG₀ r)),
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun r _ ↦ mul_nonneg (mul_nonneg hK.le hE) (hF₀ r))
      (Finset.sum_nonneg fun r _ ↦ mul_nonneg (mul_nonneg hD.le hE) (hG₀ r)),
    ← Finset.mul_sum, ← Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ K * E * (3 / 2) + D * E * (3 / 2 + 3 * (J : ℝ)) := by gcongr
    _ = _ := by dsimp only [C]; ring

end AZCondensed.Slopes
