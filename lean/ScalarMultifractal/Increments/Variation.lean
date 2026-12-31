module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Projections.Face
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The variation of a function and its double increments

`sections/06-pressure.tex:178`: with `σ` the normalized `L²` deviation of `u` from its mean on a cube `Q` and
`L = ⨍_Q ⨍_Q |u(y) - u(y')|^p`, `σ^p ≤ L` for `p ≥ 2`, and `σ² ≤ (osc_Q u)^{2-p} L` for `p < 2`. With Hölder's
inequality for the sum over a family of cubes both cases read `∑ w σ^p ≤ (∑ w (osc_Q u)^p)^{1-θ} (∑ w L)^θ`,
`θ = min {1, p/2}`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Section4.Support (normalizedL2On normalizedL2On_sq normalizedL2On_nonneg)
open scoped ENNReal

namespace ScalarMultifractal.Increments

variable {d : ℕ}

private theorem measurable_double {u : Vec d → ℝ} (hu : Continuous u) (p : ℝ) :
    Measurable fun z : Vec d × Vec d ↦ ENNReal.ofReal |u z.1 - u z.2| ^ p := by
  have hc : Continuous fun z : Vec d × Vec d ↦ |u z.1 - u z.2| := by fun_prop
  exact (ENNReal.measurable_ofReal.comp hc.measurable).pow_const p

private theorem measurable_increment {u : Vec d → ℝ} (hu : Continuous u) (p : ℝ) (y : Vec d) :
    Measurable fun y' ↦ ENNReal.ofReal |u y - u y'| ^ p :=
  (measurable_double hu p).comp measurable_prodMk_left

/-- Jensen's inequality for the powers `q ≥ 1` and a probability measure. -/
private theorem rpow_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) {q : ℝ} (hq : 1 ≤ q) : (∫⁻ a, f a ∂μ) ^ q ≤ ∫⁻ a, f a ^ q ∂μ := by
  have h := eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := f) (p := 1) (q := ENNReal.ofReal q)
    (by simpa using ENNReal.ofReal_le_ofReal hq)
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le] at h
  simp only [enorm_eq_self] at h
  have h := ENNReal.rpow_le_rpow h hq0.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at h

/-- The mean over `y, y' ∈ Q` of `|u(y) - u(y')|^p`. -/
@[expose] noncomputable def pairMean (u : Vec d → ℝ) (p : ℝ) (Q : Set (Vec d)) : ℝ≥0∞ :=
  (volume Q)⁻¹ * ((volume Q)⁻¹ * ∫⁻ y in Q, ∫⁻ y' in Q, ENNReal.ofReal |u y - u y'| ^ p)

/-- `pairMean` as an iterated integral for the normalized measure. -/
theorem pairMean_eq (u : Vec d → ℝ) (p : ℝ) {Q : Set (Vec d)} (h0 : volume Q ≠ 0) :
    pairMean u p Q = ∫⁻ y, ∫⁻ y', ENNReal.ofReal |u y - u y'| ^ p ∂((volume Q)⁻¹ • volume.restrict Q)
      ∂((volume Q)⁻¹ • volume.restrict Q) := by
  simp only [lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 h0), pairMean]

/-- The normalized Lebesgue measure of a cube is a probability measure. -/
theorem isProbabilityMeasure_cube (x : Vec d) (k : ℤ) :
    IsProbabilityMeasure ((volume (cube x k))⁻¹ • volume.restrict (cube x k)) :=
  ⟨by simp [ENNReal.inv_mul_cancel (volume_cube_pos x k).ne' (volume_cube_lt_top x k).ne]⟩

/-- The mean of the squares is the square of the normalized `L²` norm. -/
theorem lintegral_sq_eq {f : Vec d → ℝ} {x : Vec d} {k : ℤ} (hf : MemLp f 2 (volume.restrict (cube x k))) :
    ∫⁻ y, ENNReal.ofReal |f y| ^ (2 : ℝ) ∂((volume (cube x k))⁻¹ • volume.restrict (cube x k)) =
      ENNReal.ofReal (normalizedL2On (cube x k) f) ^ (2 : ℝ) := by
  have h0 : volume (cube x k) ≠ 0 := (volume_cube_pos x k).ne'
  have hi := hf.integrable_sq.smul_measure (ENNReal.inv_ne_top.2 h0)
  rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (normalizedL2On_nonneg _ _), normalizedL2On_sq, volumeAverage,
    ← ENNReal.toReal_inv, ← smul_eq_mul, ← integral_smul_measure,
    ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun y ↦ ?_
  rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- The square of the deviation from the mean is at most the mean of the squares of the double increments. -/
private theorem sq_normalizedL2On_le {u : Vec d → ℝ} (hu : Continuous u) (c : Vec d) (n : ℤ) :
    ENNReal.ofReal (normalizedL2On (cube c n) fun x ↦ u x - volumeAverage (cube c n) u) ^ (2 : ℝ) ≤
      pairMean u 2 (cube c n) := by
  set Q := cube c n with hQ
  have h0 : volume Q ≠ 0 := (volume_cube_pos c n).ne'
  have htop : volume Q ≠ ⊤ := (volume_cube_lt_top c n).ne
  have hr : 0 < (volume Q).toReal := ENNReal.toReal_pos h0 htop
  set μ : Measure (Vec d) := (volume Q)⁻¹ • volume.restrict Q with hμ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_cube c n
  have havg (f : Vec d → ℝ) : volumeAverage Q f = ∫ x, f x ∂μ := by
    rw [hμ, integral_smul_measure, volumeAverage, ENNReal.toReal_inv, smul_eq_mul]
  have hint {f : Vec d → ℝ} (hf : Continuous f) : Integrable f μ :=
    (IntermittentField.integrableOn_cube hf).smul_measure (ENNReal.inv_ne_top.2 h0)
  have hdev (y : Vec d) : ENNReal.ofReal |u y - volumeAverage Q u| ≤ ∫⁻ y', ENNReal.ofReal |u y - u y'| ∂μ := by
    have e : u y - volumeAverage Q u = ∫ y', (u y - u y') ∂μ := by
      rw [integral_sub (integrable_const _) (hint hu), integral_const, probReal_univ, one_smul, havg]
    rw [e]
    simpa only [← Real.enorm_eq_ofReal_abs] using enorm_integral_le_lintegral_enorm (μ := μ) fun y' ↦ u y - u y'
  rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (normalizedL2On_nonneg _ _), normalizedL2On_sq, havg,
    ofReal_integral_eq_lintegral_ofReal (hint (by fun_prop)) (.of_forall fun _ ↦ sq_nonneg _), pairMean_eq u 2 h0]
  refine lintegral_mono fun y ↦ ?_
  calc ENNReal.ofReal ((u y - volumeAverage Q u) ^ 2) = ENNReal.ofReal |u y - volumeAverage Q u| ^ (2 : ℝ) := by
        rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    _ ≤ _ := (ENNReal.rpow_le_rpow (hdev y) zero_le_two).trans 
        (rpow_lintegral_le (by simpa using (measurable_increment hu 1 y).aemeasurable) one_le_two)

/-- `σ^p ≤ L` for `p ≥ 2`. -/
private theorem rpow_normalizedL2On_le_of_two_le {u : Vec d → ℝ} (hu : Continuous u) (c : Vec d) (n : ℤ) {p : ℝ}
    (hp : 2 ≤ p) :
    ENNReal.ofReal (normalizedL2On (cube c n) fun x ↦ u x - volumeAverage (cube c n) u) ^ p ≤ pairMean u p (cube c n) := by
  have hp1 : 1 ≤ p / 2 := by linarith
  have h0 : volume (cube c n) ≠ 0 := (volume_cube_pos c n).ne'
  have htop : volume (cube c n) ≠ ⊤ := (volume_cube_lt_top c n).ne
  have := isProbabilityMeasure_cube c n
  have h := ENNReal.rpow_le_rpow (sq_normalizedL2On_le hu c n) (show 0 ≤ p / 2 by linarith)
  rw [← ENNReal.rpow_mul, mul_div_cancel₀ p two_ne_zero, pairMean_eq u 2 h0] at h
  rw [pairMean_eq u p h0]
  refine h.trans ((rpow_lintegral_le (measurable_double hu 2).lintegral_prod_right'.aemeasurable hp1).trans
    (lintegral_mono fun y ↦ ?_))
  refine (rpow_lintegral_le (measurable_increment hu 2 y).aemeasurable hp1).trans_eq ?_
  refine lintegral_congr fun y' ↦ ?_
  rw [← ENNReal.rpow_mul, mul_div_cancel₀ p two_ne_zero]

/-- `σ² ≤ (osc_Q u)^{2-p} L` for `p ≤ 2`. -/
private theorem sq_normalizedL2On_le_of_le_two {u : Vec d → ℝ} (hu : Continuous u) (c : Vec d) (n : ℤ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 2) :
    ENNReal.ofReal (normalizedL2On (cube c n) fun x ↦ u x - volumeAverage (cube c n) u) ^ (2 : ℝ) ≤
      Metric.ediam (u '' cube c n) ^ (2 - p) * pairMean u p (cube c n) := by
  refine (sq_normalizedL2On_le hu c n).trans ?_
  set Q := cube c n
  have hQ : MeasurableSet Q := measurableSet_cube c n
  set D := Metric.ediam (u '' Q) ^ (2 - p) with hD
  have key : ∫⁻ y in Q, ∫⁻ y' in Q, ENNReal.ofReal |u y - u y'| ^ (2 : ℝ) ≤
      D * ∫⁻ y in Q, ∫⁻ y' in Q, ENNReal.ofReal |u y - u y'| ^ p := by
    rw [← lintegral_const_mul _ (measurable_double hu p).lintegral_prod_right']
    refine setLIntegral_mono' hQ fun y hy ↦ ?_
    rw [← lintegral_const_mul _ (measurable_increment hu p y)]
    refine setLIntegral_mono' hQ fun y' hy' ↦ ?_
    have h : ENNReal.ofReal |u y - u y'| ≤ Metric.ediam (u '' Q) := by
      rw [← Real.dist_eq, ← edist_dist]
      exact Metric.edist_le_ediam_of_mem ⟨y, hy, rfl⟩ ⟨y', hy', rfl⟩
    calc _ = ENNReal.ofReal |u y - u y'| ^ (2 - p) * ENNReal.ofReal |u y - u y'| ^ p := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hp0]; congr 1; ring
      _ ≤ _ := mul_le_mul' (ENNReal.rpow_le_rpow h (by linarith)) le_rfl
  calc pairMean u 2 Q ≤ (volume Q)⁻¹ * ((volume Q)⁻¹ * (D * ∫⁻ y in Q, ∫⁻ y' in Q, ENNReal.ofReal |u y - u y'| ^ p)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl key)
    _ = _ := by rw [pairMean]; ring

/-- **The deviations, the oscillations and the double increments** of a continuous function on a finite family of cubes of
one scale, with weights `w`: `∑ w σ^p ≤ (∑ w osc^p)^{1-θ} (∑ w L)^θ` with `θ = min {1, p/2}`. -/
theorem sum_normalizedL2On_rpow_le {u : Vec d → ℝ} (hu : Continuous u) {p : ℝ} (hp : 0 < p) {ι : Type*} (S : Finset ι)
    (c : ι → Vec d) (n : ℤ) (w : ι → ℝ≥0∞) :
    ∑ i ∈ S, w i * ENNReal.ofReal (normalizedL2On (cube (c i) n) fun x ↦ u x - volumeAverage (cube (c i) n) u) ^ p ≤
      (∑ i ∈ S, w i * Metric.ediam (u '' cube (c i) n) ^ p) ^ (1 - min 1 (p / 2)) *
        (∑ i ∈ S, w i * pairMean u p (cube (c i) n)) ^ min 1 (p / 2) := by
  rcases le_or_gt 2 p with h2 | h2
  · rw [min_eq_left (by linarith), sub_self, ENNReal.rpow_zero, one_mul, ENNReal.rpow_one]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul' le_rfl (rpow_normalizedL2On_le_of_two_le hu _ _ h2)
  · set θ : ℝ := p / 2 with hθ
    have hθ0 : 0 < θ := by linarith
    have hθ1 : 0 < 1 - θ := by linarith
    rw [min_eq_right (by linarith)]
    have hconj : (1 / (1 - θ)).HolderConjugate (1 / θ) := by
      refine Real.holderConjugate_iff.2 ⟨by rw [lt_div_iff₀ hθ1]; linarith, ?_⟩
      rw [one_div, one_div, inv_inv, inv_inv]; ring
    have h := ENNReal.inner_le_Lp_mul_Lq S (fun i ↦ (w i * Metric.ediam (u '' cube (c i) n) ^ p) ^ (1 - θ))
      (fun i ↦ (w i * pairMean u p (cube (c i) n)) ^ θ) hconj
    simp only [← ENNReal.rpow_mul, one_div, inv_inv, mul_inv_cancel₀ hθ1.ne', mul_inv_cancel₀ hθ0.ne',
      ENNReal.rpow_one] at h
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans h
    have h1 := ENNReal.rpow_le_rpow (sq_normalizedL2On_le_of_le_two hu (c i) n hp.le h2.le) hθ0.le
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ p two_ne_zero, ENNReal.mul_rpow_of_nonneg _ _ hθ0.le, ← ENNReal.rpow_mul] at h1
    refine (mul_le_mul' le_rfl h1).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hθ1.le, ENNReal.mul_rpow_of_nonneg _ _ hθ0.le, ← ENNReal.rpow_mul,
      show (2 - p) * θ = p * (1 - θ) by rw [hθ]; ring]
    calc w i * (Metric.ediam (u '' cube (c i) n) ^ (p * (1 - θ)) * pairMean u p (cube (c i) n) ^ θ)
        = w i ^ ((1 - θ) + θ) * (Metric.ediam (u '' cube (c i) n) ^ (p * (1 - θ)) * pairMean u p (cube (c i) n) ^ θ) := by
          rw [sub_add_cancel, ENNReal.rpow_one]
      _ = _ := by rw [ENNReal.rpow_add_of_nonneg _ _ hθ1.le hθ0.le]; ring

end ScalarMultifractal.Increments
