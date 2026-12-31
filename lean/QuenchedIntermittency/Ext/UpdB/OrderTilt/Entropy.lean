module

public import QuenchedIntermittency.Ext.UpdB.OrderTilt.LogMGF
import AnomalousScaling.Fresh.Vector.Moments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # The entropy inequality for the exponential tilt

Section 11, Step 1(ii): the logarithm of the moment generating function of a symmetric sub-Gaussian
variable is at most quadratic, so the exponential tilt by `K X` has relative entropy at most `C K²`,
and every variable `Y` satisfies `E_K |Y| ≤ C (1 + K) ‖Y‖_{ψ₂}` (e.ord1.entropy).
-/

public section

open MeasureTheory ProbabilityTheory AnomalousScaling AnomalousScaling.SubGaussian
open scoped ENNReal

namespace QuenchedIntermittency.OrderTilt

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
  {b : ℝ}

omit [IsProbabilityMeasure μ] in
/-- The exponential-square moment at an admissible scale, as a Bochner integral. -/
theorem integrable_exp_sq_div (hX : AEMeasurable X μ) (hb : 0 < b)
    (h : psi2Norm X μ ≤ ENNReal.ofReal b) :
    Integrable (fun ω ↦ Real.exp (X ω ^ 2 / b ^ 2)) μ ∧ ∫ ω, Real.exp (X ω ^ 2 / b ^ 2) ∂μ ≤ 2 := by
  have h₂ := lintegral_exp_sq_le_two_of_le hX.aestronglyMeasurable hb h
  simp only [Real.norm_eq_abs, sq_abs] at h₂
  have hm : AEStronglyMeasurable (fun ω ↦ Real.exp (X ω ^ 2 / b ^ 2)) μ :=
    ((hX.pow_const 2).div_const _).exp.aestronglyMeasurable
  have h0 : ∀ᵐ ω ∂μ, 0 ≤ Real.exp (X ω ^ 2 / b ^ 2) := .of_forall fun _ ↦ (Real.exp_pos _).le
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal h0).2 (h₂.trans_lt (by norm_num))⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hm]
  exact (ENNReal.toReal_mono (by norm_num) h₂).trans_eq (by norm_num)

/-- The logarithm of the moment generating function of a symmetric sub-Gaussian variable is at
most quadratic, without an additive constant. -/
theorem cgf_le_sq_mul_sq (hs : IdentDistrib X (fun ω ↦ -X ω) μ μ) (hb : 0 < b)
    (h : psi2Norm X μ ≤ ENNReal.ofReal b) (t : ℝ) : cgf X μ t ≤ b ^ 2 * t ^ 2 := by
  have hX := hs.aemeasurable_fst
  have i₁ := integrable_exp_mul_of_psi2Norm hX hb.le h t
  have i₂ := integrable_exp_mul_of_psi2Norm hX hb.le h (-t)
  suffices hm : mgf X μ t ≤ Real.exp (b ^ 2 * t ^ 2) from
    (Real.log_le_iff_le_exp (mgf_pos i₁)).2 hm
  set a := t ^ 2 * b ^ 2 / 2 with ha
  have ha0 : 0 ≤ a := by positivity
  have he : b ^ 2 * t ^ 2 = a + a := by rw [ha]; ring
  rcases le_total a 1 with ha1 | ha1
  · have hev : mgf X μ (-t) = mgf X μ t := by
      have := (hs.comp ((measurable_id.const_mul t).exp)).integral_eq
      simp only [Function.comp_def, id_eq] at this
      simp only [mgf, this, neg_mul, mul_neg]
    obtain ⟨j₁, j₂⟩ := integrable_exp_sq_div hX hb h
    have hlog : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans_eq (by norm_num)
    have hpt (ω : Ω) : (Real.exp (t * X ω) + Real.exp (-t * X ω)) / 2 ≤
        Real.exp a * (a / 2 * Real.exp (X ω ^ 2 / b ^ 2) + (1 - a)) := by
      have h1 := Real.cosh_le_exp_half_sq (t * X ω)
      rw [Real.cosh_eq, ← neg_mul] at h1
      have h2 : (t * X ω) ^ 2 / 2 = a * Real.log 2 + a * (X ω ^ 2 / b ^ 2 - Real.log 2) := by
        rw [ha]
        field_simp
        ring
      have h3 : Real.exp (a * (X ω ^ 2 / b ^ 2 - Real.log 2)) ≤
          a / 2 * Real.exp (X ω ^ 2 / b ^ 2) + (1 - a) := by
        have := convexOn_exp.2 (Set.mem_univ (X ω ^ 2 / b ^ 2 - Real.log 2)) (Set.mem_univ 0)
          ha0 (sub_nonneg.2 ha1) (add_sub_cancel a 1)
        simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one, Real.exp_sub,
          Real.exp_log two_pos] at this
        exact this.trans_eq (by ring)
      refine h1.trans ?_
      rw [h2, Real.exp_add]
      exact mul_le_mul (Real.exp_le_exp.2 (mul_le_of_le_one_right ha0 hlog)) h3
        (Real.exp_pos _).le (Real.exp_pos _).le
    have hI := integral_mono ((i₁.add i₂).div_const 2)
      (((j₁.const_mul (a / 2)).add (integrable_const (1 - a))).const_mul (Real.exp a)) hpt
    have e₁ : ∫ ω, (Real.exp (t * X ω) + Real.exp (-t * X ω)) / 2 ∂μ = mgf X μ t := by
      rw [integral_div, integral_add i₁ i₂]
      change (mgf X μ t + mgf X μ (-t)) / 2 = _
      rw [hev]
      ring
    simp only [Pi.add_apply] at hI
    rw [e₁, integral_const_mul, integral_add (j₁.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hI
    refine hI.trans ?_
    rw [he, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    refine le_trans ?_ (Real.one_le_exp ha0)
    nlinarith only [mul_le_mul_of_nonneg_left j₂ (by positivity : 0 ≤ a / 2)]
  · obtain ⟨j₁, j₂⟩ := integrable_exp_mul_abs hX hb.le h |t|
    rw [sq_abs, ← ha] at j₂
    refine (integral_mono i₁ j₁ fun ω ↦ ?_).trans (j₂.trans ?_)
    · rw [← abs_mul]
      exact Real.exp_le_exp.2 (le_abs_self _)
    · rw [he, Real.exp_add]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have := Real.add_one_le_exp a
      linarith only [this, ha1]

private theorem integral_le_of_integral_exp_le {ν : Measure Ω} [IsProbabilityMeasure ν]
    {u : Ω → ℝ} {c : ℝ} (hu : Integrable u ν) (he : Integrable (fun ω ↦ Real.exp (u ω)) ν)
    (h : ∫ ω, Real.exp (u ω) ∂ν ≤ Real.exp c) : ∫ ω, u ω ∂ν ≤ c := by
  have hI := integral_mono (hu.sub (integrable_const c))
    ((he.div_const (Real.exp c)).sub (integrable_const (1 : ℝ))) (fun ω ↦ by
      have := Real.add_one_le_exp (u ω - c)
      rw [Real.exp_sub] at this
      change u ω - c ≤ Real.exp (u ω) / Real.exp c - 1
      linarith only [this])
  simp only [Pi.sub_apply] at hI
  rw [integral_sub hu (integrable_const _), integral_sub (he.div_const _) (integrable_const _),
    integral_div, integral_const, integral_const, probReal_univ, one_smul, one_smul] at hI
  have := (div_le_one (Real.exp_pos c)).2 h
  linarith only [hI, this]

/-- The second moment of `Y` under the exponential tilt by `K X`, by the entropy inequality. -/
theorem integral_sq_tilted_le (hs : IdentDistrib X (fun ω ↦ -X ω) μ μ) (hb : 0 < b)
    (h : psi2Norm X μ ≤ ENNReal.ofReal b) (hY : AEMeasurable Y μ) {τ : ℝ} (hτ : 0 < τ)
    (hYτ : psi2Norm Y μ ≤ ENNReal.ofReal τ) (K : ℝ) :
    MemLp Y 2 (μ.tilted (fun ω ↦ K * X ω)) ∧
      ∫ ω, Y ω ^ 2 ∂μ.tilted (fun ω ↦ K * X ω) ≤ τ ^ 2 * (1 + 4 * b ^ 2 * K ^ 2) := by
  have hX := hs.aemeasurable_fst
  have iK (t : ℝ) := integrable_exp_mul_of_psi2Norm hX hb.le h t
  set ν := μ.tilted (fun ω ↦ K * X ω) with hν
  have : IsProbabilityMeasure ν := isProbabilityMeasure_tilted (iK K)
  have hac : ν ≪ μ := tilted_absolutelyContinuous _ _
  have hX1 := (memLp_two_of_psi2Norm hX hb.le h).1.integrable one_le_two
  have hX0 : ∫ ω, X ω ∂μ = 0 := by
    have := hs.integral_eq
    rw [integral_neg] at this
    linarith only [this]
  have hm1 := one_le_mgf hX1 hX0 (iK K)
  obtain ⟨j₁, j₂⟩ := integrable_exp_sq_div hY hτ hYτ
  have hYm : AEStronglyMeasurable Y ν := (hY.mono_ac hac).aestronglyMeasurable
  -- the two exponentials under the tilt
  have eX : ∫ ω, Real.exp (K * X ω) ∂ν ≤ Real.exp (cgf X μ (2 * K)) := by
    rw [exp_cgf (iK _), hν, integral_exp_tilted]
    have e : ∀ ω, ((fun ω ↦ K * X ω) + fun ω ↦ K * X ω) ω = 2 * K * X ω := fun ω ↦ by
      simp only [Pi.add_apply]
      ring
    simp only [e]
    exact div_le_self mgf_nonneg hm1
  have iX : Integrable (fun ω ↦ Real.exp (K * X ω)) ν := by
    refine (integrable_tilted_iff (iK K) _).2 ((iK (2 * K)).congr (.of_forall fun ω ↦ ?_))
    simp only [smul_eq_mul, ← Real.exp_add]
    ring_nf
  have iX' : Integrable (fun ω ↦ K * X ω) ν :=
    ((memLp_tilted_mul (mem_interior_integrableExpSet hX hb.le h K) 1).integrable
      le_rfl).const_mul K
  have iY2 : Integrable (fun ω ↦ Y ω ^ 2) ν := by
    have hY4 : MemLp (fun ω ↦ Y ω ^ 2) 2 μ := by
      have h4 := (Fresh.Vector.integral_pow_le_of_psi2Norm (S := fun ω ↦ |Y ω|)
        (continuous_abs.measurable.comp_aemeasurable hY) (fun _ ↦ abs_nonneg _) hτ.le
        ((psi2Norm_norm Y).trans_le hYτ) four_ne_zero).1
      refine (memLp_two_iff_integrable_sq (hY.pow_const 2).aestronglyMeasurable).2
        (h4.congr (.of_forall fun ω ↦ ?_))
      change |Y ω| ^ 4 = (Y ω ^ 2) ^ 2
      rw [← sq_abs (Y ω)]
      ring
    have he : MemLp (fun ω ↦ Real.exp (K * X ω)) 2 μ := by
      refine (memLp_two_iff_integrable_sq (iK K).1).2 ((iK (2 * K)).congr (.of_forall fun ω ↦ ?_))
      change Real.exp (2 * K * X ω) = Real.exp (K * X ω) ^ 2
      rw [← Real.exp_nat_mul]
      push_cast
      ring_nf
    exact (integrable_tilted_iff (iK K) _).2 (he.integrable_mul hY4)
  have iU : Integrable (fun ω ↦ Y ω ^ 2 / τ ^ 2 - K * X ω) ν := (iY2.div_const _).sub iX'
  have eU : ∀ ω, (K * X ω) + (Y ω ^ 2 / τ ^ 2 - K * X ω) = Y ω ^ 2 / τ ^ 2 := fun ω ↦ by ring
  have iU' : Integrable (fun ω ↦ Real.exp (Y ω ^ 2 / τ ^ 2 - K * X ω)) ν := by
    refine (integrable_tilted_iff (iK K) _).2 (j₁.congr (.of_forall fun ω ↦ ?_))
    simp only [smul_eq_mul, ← Real.exp_add, eU]
  have hU : ∫ ω, Real.exp (Y ω ^ 2 / τ ^ 2 - K * X ω) ∂ν ≤ Real.exp (Real.log 2) := by
    rw [hν, integral_exp_tilted, Real.exp_log two_pos]
    simp only [Pi.add_apply, eU]
    exact (div_le_self (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hm1).trans j₂
  have r₁ := integral_le_of_integral_exp_le iU iU' hU
  have r₂ := integral_le_of_integral_exp_le iX' iX eX
  rw [integral_sub (iY2.div_const _) iX', integral_div] at r₁
  have r₃ := cgf_le_sq_mul_sq hs hb h (2 * K)
  have hlog : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans_eq (by norm_num)
  refine ⟨(memLp_two_iff_integrable_sq hYm).2 iY2, ?_⟩
  have : (∫ ω, Y ω ^ 2 ∂ν) / τ ^ 2 ≤ 1 + 4 * b ^ 2 * K ^ 2 := by nlinarith only [r₁, r₂, r₃, hlog]
  rwa [div_le_iff₀' (by positivity)] at this

/-- (e.ord1.entropy): the mean of `|Y|` under the exponential tilt by `K X` is at most
`C (1 + K) ‖Y‖_{ψ₂}`, with `C` depending only on a bound `b` for the norm of `X`. -/
theorem integral_abs_tilted_le (hs : IdentDistrib X (fun ω ↦ -X ω) μ μ) (hb : 0 < b)
    (h : psi2Norm X μ ≤ ENNReal.ofReal b) (hY : AEMeasurable Y μ) {τ : ℝ} (hτ : 0 < τ)
    (hYτ : psi2Norm Y μ ≤ ENNReal.ofReal τ) {K : ℝ} (hK : 0 ≤ K) :
    Integrable Y (μ.tilted (fun ω ↦ K * X ω)) ∧
      ∫ ω, |Y ω| ∂μ.tilted (fun ω ↦ K * X ω) ≤ (1 + 2 * b ^ 2) * (1 + K) * τ := by
  obtain ⟨h₁, h₂⟩ := integral_sq_tilted_le hs hb h hY hτ hYτ K
  set ν := μ.tilted (fun ω ↦ K * X ω)
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_tilted (integrable_exp_mul_of_psi2Norm hs.aemeasurable_fst hb.le h K)
  have i₁ := h₁.integrable one_le_two
  refine ⟨i₁, ?_⟩
  have hs' : 0 < 2 * (1 + K) * τ := by positivity
  have hI := integral_mono i₁.abs ((h₁.integrable_sq.add
      (integrable_const (((1 + K) * τ) ^ 2))).div_const (2 * (1 + K) * τ)) (fun ω ↦ by
    change |Y ω| ≤ (Y ω ^ 2 + ((1 + K) * τ) ^ 2) / (2 * (1 + K) * τ)
    rw [le_div_iff₀ hs', ← sq_abs (Y ω)]
    nlinarith only [sq_nonneg (|Y ω| - (1 + K) * τ)])
  simp only [Pi.add_apply] at hI
  rw [integral_div, integral_add h₁.integrable_sq (integrable_const _), integral_const,
    probReal_univ, one_smul] at hI
  refine hI.trans ((div_le_iff₀ hs').2 ?_)
  have hτ2 : 0 < τ ^ 2 := by positivity
  have : 1 + 4 * b ^ 2 * K ^ 2 + (1 + K) ^ 2 ≤ (1 + 2 * b ^ 2) * (1 + K) * (2 * (1 + K)) := by
    nlinarith only [mul_nonneg (sq_nonneg b) hK, sq_nonneg b, hK, sq_nonneg K]
  nlinarith only [h₂, mul_le_mul_of_nonneg_left this hτ2.le]

end QuenchedIntermittency.OrderTilt
