module

public import AZCondensed.Slopes.Conditional2.ShellAlgebra
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import AZCondensed.Slopes.Conditional2.Geometry
import AZCondensed.Slopes.Conditional2.Readout
import AZCondensed.Slopes.BandRowA.DeletionMoments
import AZCondensed.Model.Law.Completion
import AZCondensed.Maximal.FunctionB.Sigma
import AZCondensed.Fresh.AppShell.OneShell
import AZCondensed.Homogenization.Inputs.Diffusivity
import AZCondensed.Prelim.Cubes.Geometry
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # Lower and upper shell estimates for the linear slope -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Slopes

variable {d : ℕ} [NeZero d]

private theorem measurable_shell_entry_coordinate {z : Vec d} {m : ℤ}
    (hc : ∀ j : ShellField d, Continuous (oneShellTensorAt z m j))
    (hm : ∀ x : cube z m, Measurable (fun j : ShellField d ↦ oneShellTensorAt z m j x))
    {U : Set (Vec d)} (hU : U ⊆ cube z m) (r : ℤ) (i j : Fin d) :
    Measurable (fun a : (ℤ → ShellField d) × U ↦ oneShellTensorAt z m (a.1 r) ⟨a.2.1, hU a.2.2⟩ i j) := by
  let f (a : (ℤ → ShellField d) × U) : ShellField d × U := (a.1 r, a.2)
  have hc' : Measurable (fun a : (ℤ → ShellField d) × U ↦ a.1 r) :=
    (ShellField.measurable_shellCoordinate r).comp measurable_fst
  have hf : Measurable f := hc'.prodMk measurable_snd
  have H := measurable_oneShellTensorAt_readout (z := z) (m := m) hc hm hU i j
  have H' := H.comp hf
  exact H'

/-- Proposition 8.2 (lower shell). The lower shell contribution has a moment that decays
geometrically in the distance between the middle scale and the shell. -/
theorem eLpNorm_linearSlopeShell_lower_le
    (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C > 0, ∀ J : ℕ, 64 ≤ J →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (m L c : ℤ), blockLength γ ≤ m - L →
      (J : ℤ) * blockLength γ ≤ L - c → m - c ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ (z z' : Vec d), z ∈ cube 0 (m - 2) → z' ∈ cube z (L - 2) →
    ∀ r : ℤ, c < r → r ≤ L → ∀ q : ℝ, 1 ≤ q →
    let S := fun ω : ℤ → ShellField d ↦ linearSlopeShell M m L c z z' r (ω r)
    Measurable S ∧
    eLpNorm (fun ω ↦ matrixOperatorNorm (S ω)) (ENNReal.ofReal q) M.P.toMeasure ≤
      ENNReal.ofReal (C * Real.sqrt (q * γ) * (3 : ℝ) ^ (-(d : ℝ) * ((L : ℝ) - r) / 2)) := by
  obtain ⟨_, _, hs⟩ := one_shell_tensor_spec (d := d)
  obtain ⟨K, hK, H⟩ := eLpNorm_one_shell_tensor_nested_sub_le (d := d)
  let D := 8 * cstar ^ (-(1 / 2 : ℝ))
  have hD : 0 < D := by dsimp [D]; exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hcstar.1 _)
  let C := (d : ℝ) ^ 2 * (K * D)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hC : 0 < C := mul_pos (sq_pos_of_pos hdpos) (mul_pos hK hD)
  refine ⟨C, hC, ?_⟩
  intro J hJ
  obtain ⟨C₀, hC₀, γ₀, hγ₀, hγ₀', Hσ⟩ :=
    sigmaBar_comparison_of_local_gap_of_inputs d hd J hJ cstar hcstar (sigmaBar_scale_bounds d)
  refine ⟨C₀, hC₀, γ₀, hγ₀, hγ₀', ?_⟩
  intro γ hγ hγmax p hp hpγ M hM hR m L c hML hLc hmc z z' hz hz' r hcr hrL q hq S
  have hγ₁ : γ < 1 := hγmax.trans_lt (hγ₀'.trans_lt (inv_lt_one_of_one_lt₀
    (by have := (le_max_left 256 (3 * (J : ℝ))).trans hC₀; linarith)))
  have hh : 0 < blockLength γ := Int.ceil_pos.2
    (mul_pos (by norm_num) (abs_pos.2 (Real.logb_neg (by norm_num) hγ hγ₁).ne))
  have hLm : L < m := by omega
  have hcL : c < L := by omega
  have hU : cube z L ⊆ cube (0 : Vec d) m :=
    fun _ hx ↦ (slope_subcube_interior hz hLm hx).1
  have hxV (x : cube z' c) := slope_subcube_interior hz' hcL x.2
  let V := cube z' c
  let A (a : (ℤ → ShellField d) × V) :=
    oneShellTensorAt 0 m (a.1 r) ⟨a.2.1, hU (hxV a.2).1⟩ -
    oneShellTensorAt z L (a.1 r) ⟨a.2.1, (hxV a.2).1⟩
  have htop := hs γ cstar M hM hR 0 m r (hrL.trans hLm.le)
  have hmid := hs γ cstar M hM hR z L r hrL
  have hA (i j : Fin d) : Measurable (fun a ↦ A a i j) := by
    have H₁ := measurable_shell_entry_coordinate (z := (0 : Vec d)) (m := m)
      (fun j ↦ (htop.1 j).1) (fun x ↦ (htop.2.1 x).1) (U := V)
      (fun x hx ↦ hU (hxV ⟨x, hx⟩).1) r i j
    have H₂ := measurable_shell_entry_coordinate (z := z) (m := L)
      (fun j ↦ (hmid.1 j).1) (fun x ↦ (hmid.2.1 x).1) (U := V)
      (fun x hx ↦ (hxV ⟨x, hx⟩).1) r i j
    exact H₁.sub H₂
  let μ := M.P.toMeasure
  let R := (3 : ℝ) ^ (-(d : ℝ) * ((L : ℝ) - r) / 2)
  let B := K * Real.sqrt q * (3 : ℝ) ^ (γ * (r : ℝ)) * R
  let a := (sigmaBar M c)⁻¹
  have ha : 0 ≤ a := inv_nonneg.2 (Annealed.sigmaBar M c).2.le
  have hB : 0 ≤ B := by dsimp only [B, R]; positivity
  have hAq (x : V) :
      eLpNorm (fun ω ↦ matrixOperatorNorm (A (ω, x))) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal B :=
    (H γ cstar M hM hR z L r hrL ⟨x.1, (hxV x).1⟩ (hxV x).2 m hU q hq).2
  let ν (i : Fin d) := weightedCubeMeasure z' c (affineFitWeight z' c i)
  have hentry : ∀ i j, Measurable (fun ω ↦ S ω i j) ∧
      eLpNorm (fun ω ↦ S ω i j) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (a * B) := by
    intro i j
    let F (b : (ℤ → ShellField d) × V) := A b i j
    have hF : Measurable F := hA i j
    have hFi (x : V) :
        eLpNorm (fun ω ↦ F (ω, x)) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal B := by
      refine (eLpNorm_mono_real (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (fun ω ↦ ?_)).trans (hAq x)
      exact abs_entry_le_matrixOperatorNorm (A (ω, x)) i j
    let : IsProbabilityMeasure (ν i) := affineFitWeight_measure_isProbabilityMeasure z' c i
    have hfit (ω : ℤ → ShellField d) : S ω i j = a * (∫ x, F (ω, x) ∂ν i) := by
      rw [show S ω = linearSlopeShell M m L c z z' r (ω r) from rfl, linearSlopeShell, ite_eq_left hrL]
      change a * volumeAverage V (fun x ↦ affineFitWeight z' c i x *
        (oneShellTensor 0 m (ω r) x i j - oneShellTensor z L (ω r) x i j)) = _
      congr 1
      symm
      refine integral_weightedCubeMeasure z' c (affineFitWeight_measurable z' c i)
        (fun x hx ↦ ((affineFitWeight_normalized z' c i).1 x hx).1) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun x hx ↦ hU (hxV ⟨x, hx⟩).1)
          (htop.1 (ω r)).2, ae_restrict_of_ae_restrict_of_subset (fun x hx ↦ (hxV ⟨x, hx⟩).1)
          (hmid.1 (ω r)).2] with x ht hm hx
      change A (ω, ⟨x, hx⟩) i j = _
      simp only [A, ht (hU (hxV ⟨x, hx⟩).1), hm (hxV ⟨x, hx⟩).1, Matrix.sub_apply]
    have hμ : eLpNorm (fun ω ↦ ∫ x, F (ω, x) ∂ν i) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal B :=
      eLpNorm_spatial_average_le μ (ν i) F hF hq hFi
    simp_rw [hfit]
    refine ⟨measurable_const.mul hF.stronglyMeasurable.integral_prod_right'.measurable, ?_⟩
    change eLpNorm (a • (fun ω ↦ ∫ x, F (ω, x) ∂ν i)) _ _ ≤ _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal ha, ENNReal.ofReal_mul ha]
    exact mul_le_mul' le_rfl hμ
  have hS : Measurable S := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ (hentry i j).1
  refine ⟨hS, (eLpNorm_matrixOperatorNorm_le_of_entry (by simpa using ENNReal.ofReal_le_ofReal hq)
    hS (fun i j ↦ (hentry i j).2)).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hσ := (Hσ γ hγ hγmax p hp hpγ M hM hR c r (by omega) (by omega)).2.2
  have hnorm : a * (3 : ℝ) ^ (γ * (r : ℝ)) ≤ D * Real.sqrt γ := by
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (inv_nonneg.2 (Annealed.sigmaBar M r).2.le)) (by positivity)).trans hσ
  calc
    _ = (d : ℝ) ^ 2 * (K * (Real.sqrt q * (a * (3 : ℝ) ^ (γ * (r : ℝ)))) * R) := by
      dsimp only [B]
      ring
    _ ≤ (d : ℝ) ^ 2 * (K * (Real.sqrt q * (D * Real.sqrt γ)) * R) := by gcongr
    _ = _ := by rw [Real.sqrt_mul (by linarith : 0 ≤ q)]; dsimp only [C]; ring

/-- Proposition 8.2 (upper shell). The upper-shell increment across the two averaging cells and the
change in diffusivity give the two terms in the operator-norm moment bound. -/
theorem eLpNorm_linearSlopeShell_upper_le
    (hd : 2 ≤ d) (J : ℕ) (hJ : 64 ≤ J) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C > 0, ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (m L c : ℤ), blockLength γ ≤ m - L →
      (J : ℤ) * blockLength γ ≤ L - c → m - c ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ (z z' : Vec d), z ∈ cube 0 (m - 2) → z' ∈ cube z (L - 2) →
    ∀ r : ℤ, L < r → r ≤ m → ∀ q : ℝ, 1 ≤ q →
    let S := fun ω : ℤ → ShellField d ↦ linearSlopeShell M m L c z z' r (ω r)
    Measurable S ∧
    eLpNorm (fun ω ↦ matrixOperatorNorm (S ω)) (ENNReal.ofReal q) M.P.toMeasure ≤
      ENNReal.ofReal (C * Real.sqrt (q * γ) * ((3 : ℝ) ^ (L - r) + Real.sqrt γ * blockLength γ)) := by
  obtain ⟨_, _, hs⟩ := one_shell_tensor_spec (d := d)
  obtain ⟨K, hK, HK⟩ := eLpNorm_one_shell_tensor_le (d := d)
  obtain ⟨I, hI, HI⟩ := eLpNorm_one_shell_tensor_sub_le (d := d)
  obtain ⟨R, δ, hR, hδ, hδ4, HR⟩ := sigmaBar_ratio_sub_one_le d hd J hJ cstar hcstar.1 hcstar.2
  obtain ⟨C₀, hC₀, γ₀, hγ₀, hγ₀', Hσ⟩ :=
    sigmaBar_comparison_of_local_gap_of_inputs d hd J hJ cstar hcstar (sigmaBar_scale_bounds d)
  let D := 8 * cstar ^ (-(1 / 2 : ℝ))
  have hD : 0 < D := by dsimp [D]; exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hcstar.1 _)
  let B₀ := I * Real.sqrt d + R * K
  have hB₀ : 0 < B₀ := by
    exact add_pos_of_nonneg_of_pos (mul_nonneg hI.le (Real.sqrt_nonneg _))
      (mul_pos (zero_lt_one.trans_le hR) hK)
  let C := (d : ℝ) ^ 2 * (B₀ * D)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hC : 0 < C := mul_pos (sq_pos_of_pos hdpos) (mul_pos hB₀ hD)
  refine ⟨C, hC, C₀, hC₀, min γ₀ δ, lt_min hγ₀ hδ, (min_le_left _ _).trans hγ₀', ?_⟩
  intro γ hγ hγmax p hp hpγ M hM hrot m L c hML hLc hmc z z' hz hz' r hLr hrm q hq S
  have hh : 0 < blockLength γ := Int.ceil_pos.2
    (mul_pos (by norm_num) (abs_pos.2 (Real.logb_neg (by norm_num) hγ
      ((hγmax.trans ((min_le_right _ _).trans hδ4)).trans_lt (by norm_num))).ne))
  have hLm : L < m := by omega
  have hJh : 0 < (J : ℤ) * blockLength γ := mul_pos (by omega) hh
  have hcL : c < L := by omega
  let V := cube z' c
  let U := cube z (L - 2)
  have hmid (x : V) := (slope_subcube_interior hz' hcL x.2).1
  have hmid' (y : U) : y.1 ∈ cube z L := by
    exact Prelim.mem_cube_iff_coord.2 fun i ↦
      (Prelim.mem_cube_iff_coord.1 y.2 i).trans_le
        (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (show L - 2 ≤ L by omega)) (by norm_num))
  have hV (x : V) := slope_subcube_interior hz hLm (hmid x)
  have hU (y : U) := slope_subcube_interior hz hLm (hmid' y)
  have htop := hs γ cstar M hM hrot 0 m r hrm
  let μ := M.P.toMeasure
  let a := (sigmaBar M L)⁻¹
  let b := sigmaBar M L / sigmaBar M c - 1
  let v := (3 : ℝ) ^ (γ * (r : ℝ))
  let Λ := (3 : ℝ) ^ (L - r)
  let Bval := K * Real.sqrt q * v
  let Binc := I * Real.sqrt q * v * (Real.sqrt d * Λ)
  let B := a * (Binc + |b| * Bval)
  have ha : 0 ≤ a := inv_nonneg.2 (Annealed.sigmaBar M L).2.le
  have hBval : 0 ≤ Bval := by dsimp only [Bval, v]; positivity
  have hBinc : 0 ≤ Binc := by dsimp only [Binc, v, Λ]; positivity
  let T (ω : ℤ → ShellField d) (x : cube (0 : Vec d) m) := oneShellTensorAt 0 m (ω r) x
  have hentry (i j : Fin d) : Measurable (fun ω ↦ S ω i j) ∧
      eLpNorm (fun ω ↦ S ω i j) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal B := by
    let w := affineFitWeight z' c i
    let ν := weightedCubeMeasure z' c w
    let τ := weightedCubeMeasure z (L - 2) (fun _ ↦ 1)
    let : IsProbabilityMeasure ν := affineFitWeight_measure_isProbabilityMeasure z' c i
    let : IsProbabilityMeasure τ := cubeVolumeMeasure_isProbabilityMeasure z (L - 2)
    let F (u : (ℤ → ShellField d) × V) := T u.1 ⟨u.2.1, (hV u.2).1⟩ i j
    let G (u : (ℤ → ShellField d) × U) := T u.1 ⟨u.2.1, (hU u.2).1⟩ i j
    let E (u : (ℤ → ShellField d) × (V × U)) := F (u.1, u.2.1) - G (u.1, u.2.2)
    have hcont (s : ShellField d) := (htop.1 s).1
    have hpoint (x : cube (0 : Vec d) m) := (htop.2.1 x).1
    have hF : Measurable F :=
      measurable_shell_entry_coordinate (z := (0 : Vec d)) (m := m) hcont hpoint
        (U := V) (fun x hx ↦ (hV ⟨x, hx⟩).1) r i j
    have hG : Measurable G :=
      measurable_shell_entry_coordinate (z := (0 : Vec d)) (m := m) hcont hpoint
        (U := U) (fun x hx ↦ (hU ⟨x, hx⟩).1) r i j
    have hE : Measurable E :=
      (hF.comp (measurable_fst.prodMk measurable_snd.fst)).sub
        (hG.comp (measurable_fst.prodMk measurable_snd.snd))
    have hfq (x : V) : eLpNorm (fun ω ↦ F (ω, x)) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal Bval := by
      refine (eLpNorm_mono_real (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (fun ω ↦ abs_entry_le_matrixOperatorNorm (T ω ⟨x.1, (hV x).1⟩) i j)).trans ?_
      exact (HK γ cstar M hM hrot 0 m r hrm ⟨x.1, (hV x).1⟩ (hV x).2 q hq).2
    have heq (x : V × U) : eLpNorm (fun ω ↦ E (ω, x)) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal Binc := by
      refine (eLpNorm_mono_real (hE.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (fun ω ↦ abs_entry_le_matrixOperatorNorm
          (T ω ⟨x.1.1, (hV x.1).1⟩ - T ω ⟨x.2.1, (hU x.2).1⟩) i j)).trans ?_
      refine (HI γ cstar M hM hrot 0 m r hrm ⟨x.1.1, (hV x.1).1⟩
        ⟨x.2.1, (hU x.2).1⟩ (hV x.1).2 (hU x.2).2 q hq).2.trans (ENNReal.ofReal_le_ofReal ?_)
      have hdiam := slope_vecNorm_sub_le_of_mem_cube (hmid x.1) (hmid' x.2)
      calc
        _ ≤ I * Real.sqrt q * v * (3 : ℝ) ^ (-r) * (Real.sqrt d * (3 : ℝ) ^ L) := by gcongr
        _ = Binc := by
          dsimp only [Binc, Λ]
          rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
          ring
    let A (ω : ℤ → ShellField d) := ∫ x, F (ω, x) ∂ν
    let Q (ω : ℤ → ShellField d) := ∫ x, E (ω, x) ∂ν.prod τ
    have hAq := eLpNorm_spatial_average_le μ ν F hF hq hfq
    have hQq := eLpNorm_spatial_average_le μ (ν.prod τ) E hE hq heq
    have hid (ω : ℤ → ShellField d) : S ω i j = a * (Q ω + b * A ω) := by
      have hw := affineFitWeight_measurable z' c i
      have hw₀ (x : Vec d) (hx : x ∈ V) := ((affineFitWeight_normalized z' c i).1 x hx).1
      have hAg : A ω = affineFitAverage z' c (oneShellTensor 0 m (ω r)) i j :=
        oneShellTensor_entry_weighted_integral (fun x hx ↦ (hV ⟨x, hx⟩).1) (ω r)
          (htop.1 (ω r)).2 hw hw₀ i j
      have huv : U ⊆ cube (0 : Vec d) m := fun x hx ↦ (hU ⟨x, hx⟩).1
      have hGg := oneShellTensor_entry_weighted_integral huv (ω r) (htop.1 (ω r)).2
        (w := fun _ ↦ 1) measurable_const (fun _ _ ↦ zero_le_one) i j
      simp only [one_mul] at hGg
      change (∫ x, G (ω, x) ∂τ) = volumeAverageMat U (oneShellTensor 0 m (ω r)) i j at hGg
      have hwF : IntegrableOn (fun x ↦ w x * oneShellTensor 0 m (ω r) x i j) V :=
        integrableOn_affineFitWeight_mul ((oneShellTensor_entry_integrableOn 0 m (ω r) i j).mono_set
          fun x hx ↦ (hV ⟨x, hx⟩).1)
      have hFi : Integrable (fun x ↦ F (ω, x)) ν := by
        refine integrable_weightedCubeMeasure hw hw₀ ?_ hwF
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun x hx ↦ (hV ⟨x, hx⟩).1)
          (htop.1 (ω r)).2] with x hx hx'
        exact congrFun (congrFun (hx ((hV ⟨x, hx'⟩).1)) i) j
      have hGi : Integrable (fun x ↦ G (ω, x)) τ := by
        refine integrable_weightedCubeMeasure (w := fun _ ↦ 1)
          (f := fun x ↦ oneShellTensor 0 m (ω r) x i j) measurable_const
          (fun _ _ ↦ zero_le_one) ?_ ?_
        · filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun x hx ↦ (hU ⟨x, hx⟩).1)
            (htop.1 (ω r)).2] with x hx hx'
          exact congrFun (congrFun (hx ((hU ⟨x, hx'⟩).1)) i) j
        · simpa only [one_mul] using (oneShellTensor_entry_integrableOn 0 m (ω r) i j).mono_set
            (fun x hx ↦ (hU ⟨x, hx⟩).1)
      have hQ : Q ω = A ω - ∫ x, G (ω, x) ∂τ := by
        let f (x : V) := F (ω, x)
        let g (x : U) := G (ω, x)
        change (∫ x : V × U, f x.1 - g x.2 ∂ν.prod τ) = _
        rw [integral_sub (hFi.comp_fst τ : Integrable (fun x : V × U ↦ f x.1) _)
          (hGi.comp_snd ν : Integrable (fun x : V × U ↦ g x.2) _)]
        have h₁ := integral_fun_fst (μ := ν) (ν := τ) f
        have h₂ := integral_fun_snd (μ := ν) (ν := τ) g
        rw [h₁, h₂]
        simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
        rfl
      rw [show S ω = linearSlopeShell M m L c z z' r (ω r) from rfl, linearSlopeShell,
        ite_eq_right (not_le_of_gt hLr), Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul, hQ, hAg, hGg]
      have hσ : sigmaBar M L ≠ 0 := (Annealed.sigmaBar M L).2.ne'
      have hab : a * (1 + b) = (sigmaBar M c)⁻¹ := by
        dsimp only [a, b]
        rw [add_sub_cancel, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hσ, one_mul]
      change _ - a * volumeAverageMat U (oneShellTensor 0 m (ω r)) i j = _
      rw [← hab]
      ring
    simp_rw [hid]
    have hAm : Measurable A := hF.stronglyMeasurable.integral_prod_right'.measurable
    have hQm : Measurable Q := hE.stronglyMeasurable.integral_prod_right'.measurable
    refine ⟨measurable_const.mul (hQm.add (measurable_const.mul hAm)), ?_⟩
    change eLpNorm (a • (Q + b • A)) _ _ ≤ _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal ha, ENNReal.ofReal_mul ha,
      ENNReal.ofReal_add hBinc (mul_nonneg (abs_nonneg _) hBval)]
    apply mul_le_mul' le_rfl
    refine (eLpNorm_add_le (by simpa using ENNReal.ofReal_le_ofReal hq)).trans (add_le_add hQq ?_)
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_le_mul' le_rfl hAq
  have hS : Measurable S := measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ (hentry i j).1
  refine ⟨hS, (eLpNorm_matrixOperatorNorm_le_of_entry (by simpa using ENNReal.ofReal_le_ofReal hq)
    hS (fun i j ↦ (hentry i j).2)).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hb : |b| ≤ R * Real.sqrt γ * blockLength γ :=
    HR γ hγ (hγmax.trans (min_le_right _ _)) M hM hrot c L hcL.le (by omega)
  have hσ := (Hσ γ hγ (hγmax.trans (min_le_left _ _)) p hp hpγ M hM hrot L r (by omega) (by omega)).2.2
  have hav : a * v ≤ D * Real.sqrt γ :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (inv_nonneg.2 (Annealed.sigmaBar M r).2.le)) (by dsimp only [v]; positivity)).trans hσ
  have hΛ : 0 ≤ Λ := by dsimp only [Λ]; positivity
  have hγh : 0 ≤ Real.sqrt γ * (blockLength γ : ℝ) := mul_nonneg (Real.sqrt_nonneg _) (Int.cast_nonneg hh.le)
  calc
    _ ≤ (d : ℝ) ^ 2 * (a * (Binc + (R * Real.sqrt γ * blockLength γ) * Bval)) := by
      dsimp only [B]; gcongr
    _ = (d : ℝ) ^ 2 * (Real.sqrt q * (a * v) *
        (I * Real.sqrt d * Λ + (R * K) * (Real.sqrt γ * blockLength γ))) := by
      dsimp only [Binc, Bval]; ring
    _ ≤ (d : ℝ) ^ 2 * (Real.sqrt q * (D * Real.sqrt γ) *
        (B₀ * Λ + B₀ * (Real.sqrt γ * blockLength γ))) := by
      have hi : I * Real.sqrt d ≤ B₀ := le_add_of_nonneg_right (mul_nonneg (by linarith) hK.le)
      have hk : R * K ≤ B₀ := le_add_of_nonneg_left (mul_nonneg hI.le (Real.sqrt_nonneg _))
      gcongr
    _ = _ := by rw [Real.sqrt_mul (by linarith : 0 ≤ q)]; dsimp only [C]; ring

end AZCondensed.Slopes
