module

public import AnomalousScaling.Prelim.Defs.Error
import IntermittentField.Inviscid.Measure.Slab
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Difference of cell integrals under a coordinate translation

The overlap cancels. The two remaining strips have measure at most four times
the step size, by the slab estimate from *The intermittent field*.
-/

public section

open MeasureTheory Homogenization Set
open scoped ENNReal

namespace QuenchedIntermittency.FaceAverage

variable {d : ℕ}

private theorem slide_ball {R a : ℝ} (i : Fin d) :
    translateSet (a • basisVec i) (Metric.ball (0 : Vec d) R) =
      Metric.ball (a • basisVec i) R := by
  ext x
  rw [mem_translateSet_iff_sub_mem, Metric.mem_ball, Metric.mem_ball, dist_eq_norm,
    dist_eq_norm, sub_zero]

private theorem slide_sdiff_volume {R t : ℝ} (hR : 0 < R) (ht : 0 < t) (i : Fin d)
    {W : Set (Vec d)} (hW : W ⊆ Metric.ball 0 (1 / 2))
    (hQ : Metric.ball (0 : Vec d) R ⊆ W)
    (hP : translateSet (t • basisVec i) (Metric.ball (0 : Vec d) R) ⊆ W) :
    volume (Metric.ball (0 : Vec d) R \ translateSet (t • basisVec i) (Metric.ball 0 R)) ≤
      ENNReal.ofReal (4 * t) ∧
    volume (translateSet (t • basisVec i) (Metric.ball (0 : Vec d) R) \ Metric.ball 0 R) ≤
      ENNReal.ofReal (4 * t) := by
  let Q := Metric.ball (0 : Vec d) R
  let P := translateSet (t • basisVec i) Q
  have hq (x : Vec d) : x ∈ Q ↔ ∀ j, |x j| < R := by
    rw [Metric.mem_ball, dist_pi_lt_iff hR]
    simp only [Real.dist_eq, Pi.zero_apply, sub_zero]
  have hp (x : Vec d) : x ∈ P ↔ ∀ j, |x j - if j = i then t else 0| < R := by
    change x ∈ translateSet (t • basisVec i) Q ↔ _
    rw [slide_ball, Metric.mem_ball, dist_pi_lt_iff hR]
    simp only [Real.dist_eq, Pi.smul_apply, basisVec_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hminus : Q \ P ⊆ IntermittentField.ivmeasA_slab d i (-R) (2 * t) := by
    rintro x ⟨hx, hx'⟩
    refine ⟨hW (hQ hx), ?_⟩
    have H := (hq x).1 hx
    have hi : ¬ |x i - t| < R := by
      intro hi
      apply hx'
      refine (hp x).2 fun j ↦ ?_
      by_cases hj : j = i
      · simpa only [hj, ite_true] using hi
      · simpa only [hj, ite_false, sub_zero] using H j
    have hxi := abs_lt.mp (H i)
    have hlow : x i - t ≤ -R := by
      by_contra! h
      exact hi (abs_lt.mpr ⟨h, by linarith only [hxi.2, ht]⟩)
    exact abs_lt.mpr ⟨by linarith only [hxi.1, ht], by linarith only [hlow, ht]⟩
  have hplus : P \ Q ⊆ IntermittentField.ivmeasA_slab d i R (2 * t) := by
    rintro x ⟨hx, hx'⟩
    refine ⟨hW (hP hx), ?_⟩
    have H := (hp x).1 hx
    have hi : ¬ |x i| < R := by
      intro hi
      apply hx'
      refine (hq x).2 fun j ↦ ?_
      by_cases hj : j = i
      · simpa only [hj] using hi
      · simpa only [hj, ite_false, sub_zero] using H j
    have hxi := abs_lt.mp (by simpa only [ite_true] using H i)
    have hu : R ≤ x i := by
      by_contra! h
      exact hi (abs_lt.mpr ⟨by linarith only [hxi.1, ht], h⟩)
    exact abs_lt.mpr ⟨by linarith only [hu, ht], by linarith only [hxi.2, ht]⟩
  have htwo : 2 * (2 * t) = 4 * t := by ring
  exact ⟨(measure_mono hminus).trans (htwo ▸ IntermittentField.ivmeasA_volume_slab_le i (-R) (2 * t)),
    (measure_mono hplus).trans (htwo ▸ IntermittentField.ivmeasA_volume_slab_le i R (2 * t))⟩

private theorem abs_setIntegral_le_sqrt_measure_mul {W S : Set (Vec d)} (hSW : S ⊆ W)
    {f : Vec d → ℝ} (hf : MemL2On W f) {m A : ℝ} (hm : 0 ≤ m) (hA : 0 ≤ A)
    (hv : volume S ≤ ENNReal.ofReal m) (hB : eLpNorm f 2 (volume.restrict W) ≤ ENNReal.ofReal A) :
    |∫ x in S, f x| ≤ Real.sqrt m * A := by
  let μ : Measure (Vec d) := volume.restrict S
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv)
  have hg : MemLp f 2 μ := hf.mono_measure (Measure.restrict_mono hSW le_rfl)
  have hi := hg.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have h₁ := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
    (by norm_num) hg.aestronglyMeasurable
  norm_num only [ENNReal.toReal_one, ENNReal.toReal_ofNat, div_one] at h₁
  have hμ : μ Set.univ ≤ ENNReal.ofReal m := by
    dsimp [μ]
    simpa only [Measure.restrict_apply_univ] using hv
  have hh : eLpNorm f 1 μ ≤ ENNReal.ofReal A * ENNReal.ofReal m ^ (1 / 2 : ℝ) :=
    h₁.trans (mul_le_mul' ((eLpNorm_mono_measure _ (Measure.restrict_mono hSW le_rfl)).trans hB)
      (ENNReal.rpow_le_rpow hμ (by norm_num)))
  rw [eLpNorm_one_eq_lintegral_enorm hg.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hi, ENNReal.ofReal_rpow_of_nonneg hm (by norm_num),
    ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul hA, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hh
  rw [← Real.norm_eq_abs, mul_comm]
  exact (norm_integral_le_integral_norm f).trans hh

/-- The change of a cell integral under a coordinate translation is bounded
by its surrounding (L^2) norm times (4sqrt{t}). -/
theorem qigrowD_integral_slide_bound {R t : ℝ} (hR : 0 < R) (ht : 0 < t) (i : Fin d)
    {W : Set (Vec d)} (hW : W ⊆ Metric.ball 0 (1 / 2))
    (hQ : Metric.ball (0 : Vec d) R ⊆ W)
    (hP : translateSet (t • basisVec i) (Metric.ball (0 : Vec d) R) ⊆ W)
    {f : Vec d → ℝ} (hf : MemL2On W f) {A : ℝ} (hA : 0 ≤ A)
    (hB : eLpNorm f 2 (volume.restrict W) ≤ ENNReal.ofReal A) :
    |(∫ x in Metric.ball (0 : Vec d) R, f (x + t • basisVec i)) -
      ∫ x in Metric.ball (0 : Vec d) R, f x| ≤ 4 * Real.sqrt t * A := by
  let Q := Metric.ball (0 : Vec d) R
  let P := translateSet (t • basisVec i) Q
  have hQm : MeasurableSet Q := measurableSet_ball
  have hPm : MeasurableSet P := by dsimp [P, Q]; rw [slide_ball]; exact measurableSet_ball
  let : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.2
    (ne_top_of_le_ne_top (Metric.isBounded_ball.measure_lt_top.ne) (measure_mono hW))
  have hi : IntegrableOn f W := hf.integrable (by norm_num)
  have hrepr : (∫ x in P, f x) - ∫ x in Q, f x =
      (∫ x in P \ Q, f x) - ∫ x in Q \ P, f x := by
    have hp := integral_inter_add_sdiff hQm (hi.mono_set hP)
    have hq := integral_inter_add_sdiff hPm (hi.mono_set hQ)
    rw [inter_comm Q P] at hq
    linarith only [hp, hq]
  obtain ⟨hm, hp⟩ := slide_sdiff_volume hR ht i hW hQ hP
  have hb₁ := abs_setIntegral_le_sqrt_measure_mul (Set.sdiff_subset.trans hQ) hf
    (by positivity : 0 ≤ 4 * t) hA hm hB
  have hb₂ := abs_setIntegral_le_sqrt_measure_mul (Set.sdiff_subset.trans hP) hf
    (by positivity : 0 ≤ 4 * t) hA hp hB
  rw [setIntegral_comp_addRight_translateSet, hrepr]
  refine (abs_sub _ _).trans ((add_le_add hb₂ hb₁).trans_eq ?_)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

end QuenchedIntermittency.FaceAverage
