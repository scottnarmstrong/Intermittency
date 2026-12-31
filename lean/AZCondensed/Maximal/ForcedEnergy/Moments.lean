module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.normalizedSize
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.coeffField
public import AZCondensed.Frozen.Defs.coarseShellAverage
public import AZCondensed.Frozen.Defs.homogenizationError
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import AZCondensed.Maximal.FunctionB2.RegularityConsequences
import AZCondensed.Slopes.SecondRemainder.Expectation
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Local forced gradient moments for the lower integral -/

public section

open MeasureTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Topology

namespace AZCondensed.Maximal

/-- Hölder for a measurable positive finite multiplier of an arbitrary function.
A measurable minorant of the product can be divided by the multiplier. -/
private theorem lintegralRootMoment_mul_le_of_measurable_left
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hfinite : ∀ᵐ ω ∂μ, f ω ≠ 0 ∧ f ω ≠ ∞)
    {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hst : r / s + r / t = 1) :
    lintegralRootMoment μ r (fun ω ↦ f ω * g ω) ≤
      lintegralRootMoment μ s f * lintegralRootMoment μ t g := by
  obtain ⟨b, hb, hle, hint⟩ :=
    exists_measurable_le_lintegral_eq μ (fun ω ↦ (f ω * g ω) ^ r)
  let a := fun ω ↦ b ω ^ (1 / r) / f ω
  have ha : AEMeasurable a μ := (hb.aemeasurable.pow_const _).div hf
  have hroot (ω : Ω) : b ω ^ (1 / r) ≤ f ω * g ω := by
    have H := ENNReal.rpow_le_rpow (hle ω) (one_div_nonneg.mpr hr.le)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one] at H
  have hag : a ≤ᵐ[μ] g :=
    Eventually.of_forall fun ω ↦ ENNReal.div_le_of_le_mul ((hroot ω).trans_eq (mul_comm _ _))
  have hprod : (fun ω ↦ (f ω * a ω) ^ r) =ᵐ[μ] b := by
    filter_upwards [hfinite] with ω hω
    dsimp only [a]
    rw [mul_comm, ENNReal.div_mul_cancel hω.1 hω.2, ← ENNReal.rpow_mul,
      one_div_mul_cancel hr.ne', ENNReal.rpow_one]
  calc
    _ = lintegralRootMoment μ r (fun ω ↦ f ω * a ω) := by
      unfold lintegralRootMoment
      rw [hint, lintegral_congr_ae hprod]
    _ ≤ lintegralRootMoment μ s f * lintegralRootMoment μ t a :=
      lintegralRootMoment_mul_le hf ha hr hs ht hst
    _ ≤ _ := mul_le_mul' le_rfl (lintegralRootMoment_mono ht.le hag)

private theorem local_forced_order_threshold (A K : ℝ) :
    ∃ δ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ δ → (32 * A * K) ^ 2 ≤ (blockLength γ : ℝ) := by
  let L : ℝ := (32 * A * K) ^ 2
  have hevent : ∀ᶠ γ : ℝ in 𝓝[>] 0, L ≤ (blockLength γ : ℝ) := by
    filter_upwards [tendsto_atBot.1 (Real.tendsto_logb_nhdsGT_zero (by norm_num : (1 : ℝ) < 3))
      (-(4 / 3) * L)] with γ hγ
    calc
      L ≤ (3 / 4 : ℝ) * (-Real.logb 3 γ) := by linarith only [hγ]
      _ ≤ (3 / 4 : ℝ) * |Real.logb 3 γ| := mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num)
      _ ≤ _ := Int.le_ceil _
  obtain ⟨δ, hδ, hlarge⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mp hevent
  exact ⟨δ, hδ, fun γ hγ hsmall ↦ hlarge ⟨hγ, hsmall⟩⟩

private theorem ofReal_four_pow {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal (a ^ (4 : ℕ)) = ENNReal.ofReal a ^ (4 : ℝ) := by
  have H := ENNReal.ofReal_rpow_of_nonneg (p := ((4 : ℕ) : ℝ)) ha (by norm_num)
  rw [Real.rpow_natCast] at H
  simpa only [Nat.cast_ofNat] using H.symm

/-- Equation (7.3). The interior gradient's order-`4q/3` lower integral moment is bounded by the
order-`2q` lower integral moment of the normalized size. -/
theorem interior_forced_gradient_lower_moment_le_of_inputs (d : ℕ) (hd : 2 ≤ d) (J₀ : ℕ)
    (hJ₀ : 64 ≤ J₀)
    (e_common_iteration : ∀ (d : ℕ) [NeZero d],
    ∃ C : ℝ, 0 < C ∧
    ∀ (M : ABKModel d) (cstar Cscalar : ℝ), 0 < cstar → 0 < Cscalar →
    (∀ j : ℤ,
      |1 - Real.sqrt (M.nu ^ 2 + cstar * M.gamma⁻¹ * (3 : ℝ) ^ (2 * M.gamma * (j : ℝ))) /
        sigmaBar M j| ≤ Cscalar * Real.sqrt M.gamma * |Real.log M.gamma| ∧
      Cscalar * Real.sqrt M.gamma * |Real.log M.gamma| ≤ 1 / 4 ∧
      (sigmaBar M j)⁻¹ * (3 : ℝ) ^ (M.gamma * (j : ℝ)) ≤
        (5 / 4 : ℝ) * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt M.gamma) →
    ∀ (x : Vec d) (b L : ℤ), b ≤ L → ∀ ω : ℤ → ShellField d,
    ∀ (u : H1Function (cube x b)) (g : VectorL2 (cube x b)),
    IsDivFormWeakSolutionOn (coeffField M.nu L ω) (cube x b) u g →
    normalizedSize M b (cube x b) u g < ⊤ →
    ∀ i : ℤ, i ≤ b →
    let eps := fun j ↦ min 1 (homogenizationError x j (1 / 16)
      (fun y ↦ coeffField M.nu L ω y - coarseShellAverage x j L ω) (sigmaBar M j))
    oscillationScaled i (cube x i) u.toFun ≤
      C * (normalizedSize M b (cube x b) u g).toReal *
        Real.exp (C * ∑ j ∈ Finset.Ioc i b, eps j))
    (e_errors_normalized : ∀ (d : ℕ) (_hd : 2 ≤ d),
    ∃ J : ℕ, 64 ≤ J ∧
    ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m L : ℤ) (q : ℝ), 1 ≤ q → q ≤ 3 * γ⁻¹ →
      AEMeasurable (fun ω ↦ homogenizationError z m (1 / 16)
        (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
        (sigmaBar M (min m L))) M.P.toMeasure ∧
      (∫⁻ ω, (ENNReal.ofReal
        (homogenizationError z m (1 / 16)
          (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
          (sigmaBar M (min m L)))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
        ENNReal.ofReal (C * Real.sqrt (q * γ) *
          ((3 : ℝ) ^ (-((max (m - L) 0 : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ))) :
    ∀ J : ℕ, J₀ ≤ J → ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z x : Vec d) (m j : ℤ), x ∈ cube z (m - 2) →
    3 ≤ m - j → ((m - j : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
    ∀ (U : (ℤ → ShellField d) → H1Function (cube z m)) (g : (ℤ → ShellField d) → VectorL2 (cube z m)),
    (∀ᵐ ω ∂M.P.toMeasure, IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z m) (U ω) (g ω)) →
    ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
    ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M j)) *
        (∫⁻ ω, (ENNReal.ofReal (vectorNormalizedL2On (cube x j) (U ω).grad)) ^ (4 * q / 3)
          ∂M.P.toMeasure) ^ (3 / (4 * q)) ≤
      ENNReal.ofReal C *
        (∫⁻ ω, (normalizedSize M m (cube z m) (U ω) (g ω)) ^ (2 * q) ∂M.P.toMeasure) ^ (1 / (2 * q)) := by
  let : NeZero d := ⟨by omega⟩
  intro J hJ cstar hcstar
  obtain ⟨C₀, hC₀, K, δ, hK, hδ, hδC₀, Hpoint⟩ :=
    interior_forced_gradient_le_outer_size_of_inputs d hd J (hJ₀.trans hJ) cstar hcstar
      e_common_iteration
  obtain ⟨Jerr, _, Herr⟩ := e_errors_normalized d hd
  obtain ⟨B, β, hB, hβ, hβ₄, Herr⟩ := Herr cstar hcstar.1 hcstar.2
  refine ⟨C₀, hC₀, ?_⟩
  intro A hA
  obtain ⟨δ', hδ', hlength⟩ := local_forced_order_threshold A K
  let C := K * (1 + 2 * B) ^ 4 * 2
  have hbase : 1 ≤ 1 + 2 * B := by linarith
  have hC : 1 ≤ C :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hbase)) (by norm_num)
  refine ⟨C, min δ (min β δ'), hC, lt_min hδ (lt_min hβ hδ'),
    (min_le_left _ _).trans hδC₀, ?_⟩
  intro γ hγ hsmall p hp hpr M hM hR z x m j hx hj hgap U g hsol q hq hqA
  have hγδ := hsmall.trans (min_le_left _ _)
  have hγβ := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγδ' := hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hlen := hlength γ hγ hγδ'
  have hp₀ : 0 ≤ p := by linarith
  have hq₀ : 0 < q := by linarith
  have hC₀' : 1 ≤ C₀ := (by norm_num : (1 : ℝ) ≤ 256).trans ((le_max_left _ _).trans hC₀)
  have hprod : (32 * A * K * (p * Real.sqrt γ)) ^ 2 ≤ 1 := calc
    _ = p ^ 2 * γ * (32 * A * K) ^ 2 := by
      rw [mul_pow (32 * A * K), mul_pow p, Real.sq_sqrt hγ.le]
      ring
    _ ≤ p ^ 2 * γ * blockLength γ := mul_le_mul_of_nonneg_left hlen (by positivity)
    _ ≤ 1 := hpr.trans (inv_le_one_of_one_le₀ hC₀')
  have horder : 32 * A * K * (p * Real.sqrt γ) ≤ 1 := by
    apply (sq_le_sq₀ (by positivity) zero_le_one).1
    rwa [one_pow]
  have hqγ : 32 * q * Real.sqrt γ ≤ 1 := calc
    _ ≤ 32 * (A * p) * Real.sqrt γ := by gcongr
    _ ≤ 32 * (A * p) * Real.sqrt γ * K := le_mul_of_one_le_right (by positivity) hK
    _ = 32 * A * K * (p * Real.sqrt γ) := by ring
    _ ≤ 1 := horder
  have hDOrd : 8 * q ≤ 1 / (K * Real.sqrt γ) := by
    apply (le_div_iff₀ (by positivity)).2
    calc
      8 * q * (K * Real.sqrt γ) ≤ 32 * (A * p) * (K * Real.sqrt γ) := by
        gcongr
        linarith only [hqA, hq]
      _ = 32 * A * K * (p * Real.sqrt γ) := by ring
      _ ≤ 1 := horder
  have hγ₄ := hγβ.trans hβ₄
  have hγsqrt : Real.sqrt γ ≤ 1 := (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith⟩
  have hErrOrd : 32 * q * γ ≤ 1 := calc
    _ = (32 * q * Real.sqrt γ) * Real.sqrt γ := by
      conv_lhs => rw [← Real.sq_sqrt hγ.le]
      ring
    _ ≤ 1 := by
      simpa only [one_mul] using mul_le_mul hqγ hγsqrt (Real.sqrt_nonneg γ) zero_le_one
  have hjm : j + 2 ≤ m := by omega
  obtain ⟨hE, hEm⟩ := Herr γ hγ hγβ M hM hR x (j + 2) m (32 * q) (by linarith)
    (by rw [← div_eq_mul_inv]; exact (le_div_iff₀ hγ).2 (hErrOrd.trans (by norm_num)))
  rw [min_eq_left hjm] at hE
  rw [min_eq_left hjm, max_eq_right (sub_nonpos.mpr hjm), Int.cast_zero, neg_zero, zero_div,
    Real.rpow_zero] at hEm
  obtain ⟨D, hD, hDm, HD⟩ := Hpoint γ hγ hγδ p hp hpr M hM hR z m
  let μ := M.P.toMeasure.completion
  let : IsProbabilityMeasure μ := ⟨(Measure.completion_apply M.P.toMeasure _).trans measure_univ⟩
  let Ω := NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure
  let E : Ω → ℝ := fun ω ↦ homogenizationError x (j + 2) (1 / 16)
    (fun y ↦ coeffField M.nu m ω y - coarseShellAverage x (j + 2) m ω) (sigmaBar M (j + 2))
  let e : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (E ω)
  let W : Ω → ℝ≥0∞ := fun ω ↦ 1 + e ω
  let V : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (D ω)
  obtain ⟨hem, heint⟩ := lintegralRootMoment_completion M.P.toMeasure hE.ennreal_ofReal (32 * q)
  have he : lintegralRootMoment μ (32 * q) e ≤ ENNReal.ofReal (2 * B) := by
    rw [heint]
    refine hEm.trans (ENNReal.ofReal_le_ofReal ?_)
    have hs : Real.sqrt (32 * q * γ) ≤ 1 := (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith⟩
    calc
      _ ≤ B * 1 * (1 + 1) := by gcongr
      _ = _ := by ring
  have hWm : AEMeasurable W μ := hem.const_add _
  have hW : lintegralRootMoment μ (32 * q) W ≤ ENNReal.ofReal (1 + 2 * B) := by
    have H := ENNReal.lintegral_Lp_add_le (aemeasurable_const (b := (1 : ℝ≥0∞))) hem
      (by linarith : 1 ≤ 32 * q)
    simp only [ENNReal.one_rpow, lintegral_one, measure_univ] at H
    exact H.trans ((add_le_add_right he 1).trans_eq
      (by rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_comm]))
  have hVm : AEMeasurable V μ := hD.aemeasurable.ennreal_ofReal
  have hV : lintegralRootMoment μ (8 * q) V ≤ 2 := by
    refine (lintegralRootMoment_exponent_le hVm (by positivity) hDOrd).trans
      ((ENNReal.rpow_le_rpow hDm (by positivity)).trans ?_)
    calc
      _ ≤ (2 : ℝ≥0∞) ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
        ((div_le_iff₀ (by positivity : 0 < 1 / (K * Real.sqrt γ))).2 (by linarith))
      _ = 2 := ENNReal.rpow_one _
  let W₄ : Ω → ℝ≥0∞ := fun ω ↦ W ω ^ (4 : ℝ)
  have hW₄m : AEMeasurable W₄ μ := hWm.pow_const _
  have hW₄ : lintegralRootMoment μ (8 * q) W₄ ≤ (ENNReal.ofReal (1 + 2 * B)) ^ (4 : ℝ) := by
    have H := ENNReal.rpow_le_rpow hW (by norm_num : (0 : ℝ) ≤ 4)
    simp only [lintegralRootMoment, ← ENNReal.rpow_mul] at H
    change (∫⁻ ω, (W ω ^ (4 : ℝ)) ^ (8 * q) ∂μ) ^ (1 / (8 * q)) ≤ _
    simp_rw [← ENNReal.rpow_mul, show (4 : ℝ) * (8 * q) = 32 * q by ring]
    rwa [show 1 / (32 * q) * 4 = 1 / (8 * q) by field_simp; norm_num] at H
  let F : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal K * (W₄ ω * V ω)
  have hFm : AEMeasurable F μ := (hW₄m.mul hVm).const_mul _
  have hF : lintegralRootMoment μ (4 * q) F ≤ ENNReal.ofReal C := by
    change lintegralRootMoment μ (4 * q) (fun ω ↦ ENNReal.ofReal K * (W₄ ω * V ω)) ≤ _
    rw [lintegralRootMoment_scale (f := fun ω ↦ W₄ ω * V ω) (p := 4 * q)
      (hW₄m.mul hVm) (ENNReal.ofReal K) (by positivity)]
    calc
      _ ≤ ENNReal.ofReal K * (lintegralRootMoment μ (8 * q) W₄ * lintegralRootMoment μ (8 * q) V) :=
        mul_le_mul' le_rfl (lintegralRootMoment_mul_le hW₄m hVm
          (by positivity) (by positivity) (by positivity) (by field_simp; norm_num))
      _ ≤ ENNReal.ofReal K * ((ENNReal.ofReal (1 + 2 * B)) ^ (4 : ℝ) * 2) :=
        mul_le_mul' le_rfl (mul_le_mul' hW₄ hV)
      _ = _ := by
        dsimp only [C]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_ofNat, ofReal_four_pow (by positivity), mul_assoc]
  have hFval (ω : Ω) : F ω = ENNReal.ofReal (K * (1 + E ω) ^ 4 * D ω) := by
    have hE₀ : 0 ≤ E ω := Real.sqrt_nonneg _
    dsimp only [F, W₄, W, V, e]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ofReal_four_pow (by positivity),
      ENNReal.ofReal_add zero_le_one hE₀, ENNReal.ofReal_one, mul_assoc]
  have hFfinite : ∀ᵐ ω ∂μ, F ω ≠ 0 ∧ F ω ≠ ∞ := by
    filter_upwards [HD] with ω hω
    have hE₀ : 0 ≤ E ω := Real.sqrt_nonneg _
    have hD₀ : 0 < D ω := zero_lt_one.trans_le hω.1
    rw [hFval]
    exact ⟨(ENNReal.ofReal_pos.mpr (by positivity)).ne', ENNReal.ofReal_ne_top⟩
  let G : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (vectorNormalizedL2On (cube x j) (U ω).grad)
  let N : Ω → ℝ≥0∞ := fun ω ↦ normalizedSize M m (cube z m) (U ω) (g ω)
  let c := ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M j))
  have hsol' : ∀ᵐ ω ∂μ,
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z m) (U ω) (g ω) :=
    hsol
  have hpoint : (fun ω ↦ c * G ω) ≤ᵐ[μ] fun ω ↦ F ω * N ω := by
    filter_upwards [HD, hsol'] with ω ho hs
    rw [hFval]
    change ENNReal.ofReal _ * ENNReal.ofReal _ ≤ _
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact ho.2 x j hx hj hgap (U ω) (g ω) hs
  have hmoment : lintegralRootMoment μ (4 * q / 3) (fun ω ↦ c * G ω) ≤
      ENNReal.ofReal C * lintegralRootMoment μ (2 * q) N :=
    (lintegralRootMoment_mono (by positivity) hpoint).trans
      ((lintegralRootMoment_mul_le_of_measurable_left hFm hFfinite
        (by positivity) (by positivity) (by positivity) (by field_simp; norm_num)).trans
        (mul_le_mul' hF le_rfl))
  simp_rw [lintegralRootMoment, ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 4 * q / 3)] at hmoment
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel (by positivity : 4 * q / 3 ≠ 0), ENNReal.rpow_one,
    show 1 / (4 * q / 3) = 3 / (4 * q) by field_simp] at hmoment
  dsimp only [μ] at hmoment
  rw [Slopes.remainder_lintegral_completion_eq M.P.toMeasure (fun ω ↦ G ω ^ (4 * q / 3)),
    Slopes.remainder_lintegral_completion_eq M.P.toMeasure (fun ω ↦ N ω ^ (2 * q))] at hmoment
  exact hmoment

end AZCondensed.Maximal
