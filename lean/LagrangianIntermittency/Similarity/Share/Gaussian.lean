module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # The Gaussian computations of the share of the intense cells (`04-similarity.tex:118-123`)

`lognormal v` is the law of `exp ∘ N` for `N ~ 𝒩(-v/2, v)`, the law of `L = e^{-λ}|F_λ ξ|²` with
`v = 4bλ` (`σ_λ² = v`). With `s_z = exp(-v/2 - √v z)`: `P[L > s_z] = Φ(z)` and
`E[L 1_{L > s_z}] = Φ(z + √v)` (completing the square), `E[L] = 1`, and `L` has no atoms. -/

public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace LagrangianIntermittency.Share

/-- The law of `exp N`, `N ~ 𝒩(-v/2, v)`. -/
@[expose] noncomputable def lognormal (v : ℝ≥0) : Measure ℝ :=
  (gaussianReal (-(v : ℝ) / 2) v).map Real.exp

instance (v : ℝ≥0) : IsProbabilityMeasure (lognormal v) :=
  ⟨by rw [lognormal, Measure.map_apply Real.measurable_exp MeasurableSet.univ]; simp⟩

variable {v : ℝ≥0}

private lemma gaussianReal_eq_map_std (μ : ℝ) (v : ℝ≥0) :
    gaussianReal μ v = (gaussianReal 0 1).map (fun n ↦ √(v : ℝ) * n + μ) := by
  have h1 := gaussianReal_map_const_mul (μ := 0) (v := 1) √(v : ℝ)
  have h2 := gaussianReal_map_add_const (μ := √(v : ℝ) * 0)
    (v := NNReal.mk (√(v : ℝ) ^ 2) (sq_nonneg _) * 1) μ
  have h3 : NNReal.mk (√(v : ℝ) ^ 2) (sq_nonneg _) * 1 = v := by
    ext; simp
  rw [h3, mul_zero, zero_add] at h2
  rw [mul_zero, h3] at h1
  rw [← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def]

private lemma std_Ioi (t : ℝ) : (gaussianReal 0 1).real (Ioi t) = cdf (gaussianReal 0 1) (-t) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h := gaussianReal_map_neg (μ := 0) (v := 1)
  rw [neg_zero] at h
  rw [cdf_eq_real, ← measureReal_congr Iio_ae_eq_Iic]
  conv_lhs => rw [← h]
  rw [measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Ioi, measureReal_def]
  congr 2
  ext x
  simp

private lemma gaussianReal_real_Ioi (μ c : ℝ) (hv : v ≠ 0) :
    (gaussianReal μ v).real (Ioi c) = cdf (gaussianReal 0 1) ((μ - c) / √(v : ℝ)) := by
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hv)
  rw [measureReal_def, gaussianReal_eq_map_std, Measure.map_apply (by fun_prop) measurableSet_Ioi]
  have : (fun n ↦ √(v : ℝ) * n + μ) ⁻¹' Ioi c = Ioi ((c - μ) / √(v : ℝ)) := by
    ext n
    simp only [mem_preimage, mem_Ioi]
    rw [div_lt_iff₀ hσ]
    constructor <;> intro h <;> linarith
  rw [this, ← measureReal_def, std_Ioi]
  congr 1
  rw [← neg_div, neg_sub]

/-- The tilt by `exp` moves the mean of `𝒩(-v/2, v)` to `v/2`. -/
private lemma exp_mul_gaussianPDFReal (hv : v ≠ 0) (x : ℝ) :
    exp x * gaussianPDFReal (-(v : ℝ) / 2) v x = gaussianPDFReal ((v : ℝ) / 2) v x := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  rw [gaussianPDFReal_def, gaussianPDFReal_def, mul_left_comm, ← exp_add]
  congr 2
  field_simp
  ring

private lemma integral_exp_indicator (hv : v ≠ 0) (c : ℝ) :
    ∫ y, (if c < y then exp y else 0) ∂gaussianReal (-(v : ℝ) / 2) v =
      (gaussianReal ((v : ℝ) / 2) v).real (Ioi c) := by
  rw [integral_gaussianReal_eq_integral_smul hv,
    ← integral_indicator_one measurableSet_Ioi, integral_gaussianReal_eq_integral_smul hv]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  by_cases h : c < y
  · simp [h, ← exp_mul_gaussianPDFReal hv, mul_comm]
  · simp [h]

lemma lognormal_integral_ite (hv : v ≠ 0) (z : ℝ) :
    ∫ x, (if exp (-(v : ℝ) / 2 - √(v : ℝ) * z) < x then x else 0) ∂lognormal v =
      cdf (gaussianReal 0 1) (z + √(v : ℝ)) := by
  rw [lognormal, integral_map Real.measurable_exp.aemeasurable
    (Measurable.ite measurableSet_Ioi measurable_id' measurable_const).aestronglyMeasurable]
  have : ∀ y, (if exp (-(v : ℝ) / 2 - √(v : ℝ) * z) < exp y then exp y else 0) =
      if -(v : ℝ) / 2 - √(v : ℝ) * z < y then exp y else 0 := fun y ↦ by
    simp only [exp_lt_exp]
  simp_rw [this]
  rw [integral_exp_indicator hv, gaussianReal_real_Ioi _ _ hv]
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hv)
  congr 1
  have : (v : ℝ) = √(v : ℝ) * √(v : ℝ) := (Real.mul_self_sqrt v.2).symm
  field_simp
  nlinarith [this]

lemma lognormal_real_Ioi (hv : v ≠ 0) (z : ℝ) :
    (lognormal v).real (Ioi (exp (-(v : ℝ) / 2 - √(v : ℝ) * z))) = cdf (gaussianReal 0 1) z := by
  rw [lognormal, measureReal_def, Measure.map_apply Real.measurable_exp measurableSet_Ioi]
  have : exp ⁻¹' Ioi (exp (-(v : ℝ) / 2 - √(v : ℝ) * z)) = Ioi (-(v : ℝ) / 2 - √(v : ℝ) * z) := by
    ext y; simp
  rw [this, ← measureReal_def, gaussianReal_real_Ioi _ _ hv]
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hv)
  congr 1
  field_simp
  ring

lemma ae_nonneg_lognormal (v : ℝ≥0) : ∀ᵐ x ∂lognormal v, 0 ≤ x :=
  (ae_map_iff Real.measurable_exp.aemeasurable measurableSet_Ici).2
    (ae_of_all _ fun y ↦ (exp_pos y).le)

lemma lognormal_singleton (hv : v ≠ 0) (t : ℝ) : lognormal v {t} = 0 := by
  rw [lognormal, Measure.map_apply Real.measurable_exp (measurableSet_singleton t)]
  have := nullSingletonClass_gaussianReal (μ := -(v : ℝ) / 2) hv
  refine measure_mono_null ?_ (measure_singleton (Real.log t))
  intro x hx
  by_cases ht : 0 < t
  · simp only [mem_preimage, mem_singleton_iff] at hx ⊢
    rw [← hx, Real.log_exp]
  · simp only [mem_preimage, mem_singleton_iff] at hx
    exact absurd (hx ▸ exp_pos x) ht

lemma lognormal_integral_id (v : ℝ≥0) :
    Integrable id (lognormal v) ∧ ∫ x, x ∂lognormal v = 1 := by
  have hi : Integrable (fun y ↦ exp y) (gaussianReal (-(v : ℝ) / 2) v) := by
    simpa using integrable_exp_mul_gaussianReal (μ := -(v : ℝ) / 2) (v := v) 1
  refine ⟨?_, ?_⟩
  · rw [lognormal, integrable_map_measure (by fun_prop) Real.measurable_exp.aemeasurable]
    exact hi
  · rw [lognormal, integral_map Real.measurable_exp.aemeasurable (by fun_prop)]
    have := congrFun (mgf_fun_id_gaussianReal (μ := -(v : ℝ) / 2) (v := v)) 1
    simp only [mgf, one_mul] at this
    rw [this]
    simp
    ring

end LagrangianIntermittency.Share
