module

public import AnomalousScaling.Common.SubGaussian.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import QuenchedIntermittency.Ext.UpdB.OrderTilt.Entropy
import QuenchedIntermittency.Ext.UpdB.OrderTilt.Field
import QuenchedIntermittency.Ext.UpdB.OrderTilt.LogMGF

/-! # Independence and moments under a tilt

Section 11, Step 6b, (T1)–(T3) (`12-order.tex:280–289`), for one coordinate. A tilt by a function of
one of two independent `σ`-algebras changes neither the law of the other one nor their independence.
Probabilities, first moments and Gaussian tails under the tilt by a sub-Gaussian variable are
controlled by those under the original measure.
-/

public section

open MeasureTheory ProbabilityTheory
open AnomalousScaling.SubGaussian
open scoped ENNReal Real

namespace QuenchedIntermittency.OrderTilt

section Independence

variable {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω}

/-- (T1) If `φ` is measurable with respect to the second of two independent `σ`-algebras, then the
tilt by `φ` keeps the probabilities of the first one and the independence. -/
theorem tilted_of_indep [IsProbabilityMeasure μ] (h₁ : m₁ ≤ m) (h₂ : m₂ ≤ m)
    (hind : Indep m₁ m₂ μ) {φ : Ω → ℝ} (hφ : Measurable[m₂] φ)
    (hint : Integrable (fun ω ↦ Real.exp (φ ω)) μ) :
    (∀ A, MeasurableSet[m₁] A → μ.tilted φ A = μ A) ∧ Indep m₁ m₂ (μ.tilted φ) := by
  have hprob := isProbabilityMeasure_tilted hint
  have key (A B : Set Ω) (hA : MeasurableSet[m₁] A) (hB : MeasurableSet[m₂] B) :
      μ.tilted φ (A ∩ B) = μ A * μ.tilted φ B := by
    let D (ω : Ω) := ENNReal.ofReal (Real.exp (φ ω) / ∫ ω, Real.exp (φ ω) ∂μ)
    have hD : Measurable[m₂] D := (hφ.exp.div_const _).ennreal_ofReal
    rw [tilted_apply' _ _ ((h₁ _ hA).inter (h₂ _ hB)), tilted_apply' _ _ (h₂ _ hB),
      ← lintegral_indicator ((h₁ _ hA).inter (h₂ _ hB)), ← lintegral_indicator (h₂ _ hB)]
    have hs (ω : Ω) : (A ∩ B).indicator D ω = A.indicator (fun _ ↦ 1) ω * B.indicator D ω := by
      by_cases hω : ω ∈ A <;> by_cases hω' : ω ∈ B <;> simp [hω, hω']
    change ∫⁻ ω, (A ∩ B).indicator D ω ∂μ = _
    simp only [hs]
    rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace h₁ h₂ hind
      (measurable_const.indicator hA) (hD.indicator hB), lintegral_indicator_const (h₁ _ hA),
      one_mul]
  refine ⟨fun A hA ↦ ?_, ?_⟩
  · have h := key A Set.univ hA MeasurableSet.univ
    rwa [Set.inter_univ, measure_univ, mul_one] at h
  · rw [Indep_iff]
    intro A B hA hB
    have h := key A Set.univ hA MeasurableSet.univ
    rw [Set.inter_univ, measure_univ, mul_one] at h
    rw [key A B hA hB, h]

end Independence

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
  {b : ℝ}

/-- (T2) First moments under the tilt: `E_K Z ≤ exp (2 b² K²) (E Z²)^{1/2}` for `Z ≥ 0`. -/
theorem integral_tilted_le_sqrt (hs : IdentDistrib X (fun ω ↦ -X ω) μ μ) (hb : 0 < b)
    (h : psi2Norm X μ ≤ ENNReal.ofReal b) (K : ℝ) {Z : Ω → ℝ} (hZ : MemLp Z 2 μ)
    (hZ0 : ∀ ω, 0 ≤ Z ω) :
    Integrable Z (μ.tilted fun ω ↦ K * X ω) ∧
      ∫ ω, Z ω ∂μ.tilted (fun ω ↦ K * X ω) ≤
        Real.exp (2 * b ^ 2 * K ^ 2) * Real.sqrt (∫ ω, Z ω ^ 2 ∂μ) := by
  obtain ⟨hG, hG1, hGs⟩ := memLp_tilt_density hs hb h K
  let G (ω : Ω) := Real.exp (K * X ω) / ∫ ω, Real.exp (K * X ω) ∂μ
  have hi := integrable_exp_mul_of_psi2Norm hs.aemeasurable_fst hb.le h K
  have hG0 (ω : Ω) : 0 ≤ G ω :=
    div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  have hGi : Integrable G μ := hG.integrable one_le_two
  have hG2 : ∫ ω, G ω ^ 2 ∂μ ≤ Real.exp (4 * b ^ 2 * K ^ 2) := by
    have hsq : ∫ ω, (G ω - 1) ^ 2 ∂μ = ∫ ω, G ω ^ 2 ∂μ - 1 := by
      have e₀ : Integrable (fun ω ↦ G ω ^ 2) μ := hG.integrable_sq
      have e₁ : Integrable (fun ω ↦ 2 * G ω) μ := hGi.const_mul 2
      have e₂ : Integrable (fun ω ↦ 2 * G ω - 1) μ := e₁.sub (integrable_const 1)
      have h3 (ω : Ω) : (G ω - 1) ^ 2 = G ω ^ 2 - (2 * G ω - 1) := by ring
      simp only [h3]
      rw [integral_sub e₀ e₂, integral_sub e₁ (integrable_const 1), integral_const_mul,
        show ∫ ω, G ω ∂μ = 1 from hG1, integral_const, probReal_univ, one_smul]
      ring
    have hGs' : ∫ ω, (G ω - 1) ^ 2 ∂μ ≤ Real.exp (4 * b ^ 2 * K ^ 2) - 1 := hGs
    linarith only [hsq, hGs']
  refine ⟨(integrable_tilted_iff hi Z).2 ?_, ?_⟩
  · have hm : Integrable (fun ω ↦ (∫ ω, Real.exp (K * X ω) ∂μ) * (G ω * Z ω)) μ :=
      (hG.integrable_mul hZ).const_mul _
    refine hm.congr (.of_forall fun ω ↦ ?_)
    change _ * (Real.exp (K * X ω) / _ * Z ω) = Real.exp (K * X ω) • Z ω
    rw [smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ (integral_exp_pos hi).ne']
  · rw [integral_tilted]
    have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (f := G) (g := Z)
      Real.HolderConjugate.two_two (.of_forall hG0) (.of_forall hZ0)
      (by simpa using hG) (by simpa using hZ)
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hCS
    refine hCS.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    refine (Real.sqrt_le_sqrt hG2).trans_eq ?_
    rw [show 4 * b ^ 2 * K ^ 2 = 2 * b ^ 2 * K ^ 2 + 2 * b ^ 2 * K ^ 2 by ring, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos _).le]

/-- (T2) Probabilities under the tilt: `P_K[A] ≤ exp (2 b² K²) P[A]^{1/2}`. -/
theorem measureReal_tilted_le_sqrt (hs : IdentDistrib X (fun ω ↦ -X ω) μ μ) (hb : 0 < b)
    (h : psi2Norm X μ ≤ ENNReal.ofReal b) (K : ℝ) {A : Set Ω} (hA : MeasurableSet A) :
    (μ.tilted fun ω ↦ K * X ω).real A ≤ Real.exp (2 * b ^ 2 * K ^ 2) * Real.sqrt (μ.real A) := by
  have hZ : MemLp (A.indicator fun _ ↦ (1 : ℝ)) 2 μ := (memLp_const 1).indicator hA
  have h1 := (integral_tilted_le_sqrt hs hb h K hZ
    fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω).2
  have h2 (ω : Ω) : A.indicator (fun _ ↦ (1 : ℝ)) ω ^ 2 = A.indicator (fun _ ↦ (1 : ℝ)) ω := by
    by_cases hω : ω ∈ A <;> simp [hω]
  simp only [h2] at h1
  rwa [integral_indicator_const _ hA, integral_indicator_const _ hA, smul_eq_mul, mul_one,
    smul_eq_mul, mul_one] at h1

/-- (T3) Gaussian tails around the tilted mean. If `E exp (|Z|²/τ²) ≤ 2` for `Z` with values in a
Banach space, then `E_K exp (|Z - E_K Z|²/(C τ)²) ≤ 2` with `C² = 32 exp (2 b² K²)`. -/
theorem integral_exp_sq_sub_mean_tilted_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hs : IdentDistrib X (fun ω ↦ -X ω) μ μ) (hb : 0 < b)
    (h : psi2Norm X μ ≤ ENNReal.ofReal b) (K : ℝ) {Z : Ω → E} (hZ : AEStronglyMeasurable Z μ)
    {τ : ℝ} (hτ : 0 < τ) (hZi : Integrable (fun ω ↦ Real.exp (‖Z ω‖ ^ 2 / τ ^ 2)) μ)
    (hZ2 : ∫ ω, Real.exp (‖Z ω‖ ^ 2 / τ ^ 2) ∂μ ≤ 2) :
    let ν := μ.tilted fun ω ↦ K * X ω
    let C := Real.sqrt (32 * Real.exp (2 * b ^ 2 * K ^ 2))
    Integrable Z ν ∧ Integrable (fun ω ↦ Real.exp (‖Z ω - ∫ ω, Z ω ∂ν‖ ^ 2 / (C * τ) ^ 2)) ν ∧
      ∫ ω, Real.exp (‖Z ω - ∫ ω, Z ω ∂ν‖ ^ 2 / (C * τ) ^ 2) ∂ν ≤ 2 := by
  intro ν C
  have hi := integrable_exp_mul_of_psi2Norm hs.aemeasurable_fst hb.le h K
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_tilted hi
  have hac : ν ≪ μ := tilted_absolutelyContinuous _ _
  have hZν : AEStronglyMeasurable Z ν := hZ.mono_ac hac
  set Q := 2 * Real.exp (2 * b ^ 2 * K ^ 2) with hQ
  have hQ1 : 2 ≤ Q := by
    have := Real.one_le_exp (show 0 ≤ 2 * b ^ 2 * K ^ 2 by positivity)
    linarith only [this, hQ]
  let u (ω : Ω) := ‖Z ω‖ ^ 2 / (2 * τ ^ 2)
  have hu0 (ω : Ω) : 0 ≤ u ω := by positivity
  have hum : AEStronglyMeasurable u ν := (by fun_prop : Continuous fun z : E ↦ ‖z‖ ^ 2 / (2 * τ ^ 2)).comp_aestronglyMeasurable hZν
  -- the exponential moment at half the rate
  have husq (ω : Ω) : Real.exp (u ω) ^ 2 = Real.exp (‖Z ω‖ ^ 2 / τ ^ 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    simp only [u]
    push_cast
    field_simp
  have hexp : MemLp (fun ω ↦ Real.exp (u ω)) 2 μ :=
    (memLp_two_iff_integrable_sq ((by fun_prop : Continuous fun z : E ↦
      Real.exp (‖z‖ ^ 2 / (2 * τ ^ 2))).comp_aestronglyMeasurable hZ)).2 (hZi.congr (.of_forall fun ω ↦ (husq ω).symm))
  obtain ⟨he, heQ⟩ := integral_tilted_le_sqrt hs hb h K hexp fun ω ↦ (Real.exp_pos _).le
  have heQ' : ∫ ω, Real.exp (u ω) ∂ν ≤ Q := by
    refine heQ.trans ?_
    simp only [husq]
    have : Real.sqrt (∫ ω, Real.exp (‖Z ω‖ ^ 2 / τ ^ 2) ∂μ) ≤ 2 := by
      rw [Real.sqrt_le_left two_pos.le]
      linarith only [hZ2]
    rw [hQ, mul_comm 2 (Real.exp _)]
    exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
  have huexp (ω : Ω) : u ω ≤ Real.exp (u ω) := by linarith only [Real.add_one_le_exp (u ω)]
  have hui : Integrable u ν := he.mono' hum (.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (hu0 ω)]
    exact huexp ω)
  have huQ : ∫ ω, u ω ∂ν ≤ Q := (integral_mono hui he huexp).trans heQ'
  have hZ2' : MemLp Z 2 ν := (memLp_two_iff_integrable_sq_norm hZν).2
    ((hui.const_mul (2 * τ ^ 2)).congr (.of_forall fun ω ↦ by
      simp only [u]
      field_simp))
  have hZ1 : Integrable Z ν := hZ2'.integrable one_le_two
  refine ⟨hZ1, ?_⟩
  set a := ∫ ω, Z ω ∂ν with ha
  have hmean : ‖a‖ ^ 2 ≤ 2 * τ ^ 2 * Q := by
    have h1 : ‖a‖ ≤ ∫ ω, ‖Z ω‖ ∂ν := norm_integral_le_integral_norm _
    have h2 : 0 ≤ ∫ ω, (‖Z ω‖ - ∫ ω, ‖Z ω‖ ∂ν) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
    have e₀ : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) ν := hZ2'.integrable_norm_pow two_ne_zero
    set c := ∫ ω, ‖Z ω‖ ∂ν with hc
    have h3 (ω : Ω) : (‖Z ω‖ - c) ^ 2 = ‖Z ω‖ ^ 2 - (2 * c * ‖Z ω‖ - c ^ 2) := by ring
    have e₁ : Integrable (fun ω ↦ 2 * c * ‖Z ω‖) ν := hZ1.norm.const_mul _
    have e₂ : Integrable (fun ω ↦ 2 * c * ‖Z ω‖ - c ^ 2) ν := e₁.sub (integrable_const _)
    simp only [h3] at h2
    rw [integral_sub e₀ e₂, integral_sub e₁ (integrable_const _), integral_const_mul, ← hc,
      integral_const, probReal_univ, one_smul] at h2
    have h4 : ∫ ω, ‖Z ω‖ ^ 2 ∂ν = 2 * τ ^ 2 * ∫ ω, u ω ∂ν := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      simp only [u]
      field_simp
    have h5 := mul_le_mul_of_nonneg_left huQ (show 0 ≤ 2 * τ ^ 2 by positivity)
    have h6 := pow_le_pow_left₀ (norm_nonneg a) h1 2
    linarith only [h2, h4, h5, h6]
  have hC : C ^ 2 = 16 * Q := by
    rw [Real.sq_sqrt (by positivity), hQ]
    ring
  -- the exponent at the rate `(C τ)⁻²`
  let p := (4 * Q)⁻¹
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hQ1])
  have hpQ : p * Q = 1 / 4 := by
    simp only [p]
    field_simp
  have hbound (ω : Ω) : Real.exp (‖Z ω - a‖ ^ 2 / (C * τ) ^ 2) ≤
      Real.exp (1 / 4) * (1 - p + p * Real.exp (u ω)) := by
    have h1 : ‖Z ω - a‖ ^ 2 ≤ 2 * ‖Z ω‖ ^ 2 + 2 * ‖a‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (Z ω) a) 2
      linarith only [this, sq_nonneg (‖Z ω‖ - ‖a‖)]
    have h2 : ‖Z ω - a‖ ^ 2 / (C * τ) ^ 2 ≤ 1 / 4 + p * u ω := by
      rw [mul_pow, hC, div_le_iff₀ (by positivity)]
      have h3 : (1 / 4 + p * u ω) * (16 * Q * τ ^ 2) = 4 * τ ^ 2 * Q + 2 * ‖Z ω‖ ^ 2 := by
        simp only [p, u]
        field_simp
        ring
      rw [h3]
      linarith only [h1, hmean]
    refine (Real.exp_le_exp.2 h2).trans ?_
    rw [Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hcv := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (u ω)) (sub_nonneg.2 hp1) hp0
      (sub_add_cancel 1 p)
    simpa only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] using hcv
  have hri : Integrable (fun ω ↦ Real.exp (1 / 4) * (1 - p + p * Real.exp (u ω))) ν :=
    ((integrable_const _).add (he.const_mul p)).const_mul _
  have hli : Integrable (fun ω ↦ Real.exp (‖Z ω - a‖ ^ 2 / (C * τ) ^ 2)) ν :=
    hri.mono' ((by fun_prop : Continuous fun z : E ↦
      Real.exp (‖z - a‖ ^ 2 / (C * τ) ^ 2)).comp_aestronglyMeasurable hZν) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hbound ω)
  refine ⟨hli, (integral_mono hli hri hbound).trans ?_⟩
  rw [integral_const_mul, integral_add (integrable_const _) (he.const_mul p), integral_const,
    probReal_univ, one_smul, integral_const_mul]
  have h1 : 1 - p + p * ∫ ω, Real.exp (u ω) ∂ν ≤ 5 / 4 := by
    have := mul_le_mul_of_nonneg_left heQ' hp0
    linarith only [this, hpQ, hp0]
  have h2 : Real.exp (1 / 4) ≤ 4 / 3 := by
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 4) (by norm_num) (by norm_num)
    linarith only [this]
  have h3 := mul_le_mul h2 h1 (add_nonneg (sub_nonneg.2 hp1)
    (mul_nonneg hp0 (integral_nonneg fun _ ↦ (Real.exp_pos _).le))) (by norm_num)
  linarith only [h3]

end Moments

end QuenchedIntermittency.OrderTilt
