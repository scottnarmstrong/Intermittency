module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-! # Approximation of tests of quadratic growth (Proposition 10.11, Step 2)

Source: `sections/10b-heights.tex:141`. A continuous function with at most quadratic growth is, up
to `ε (e^z + e^{-z})`, smooth with compact support. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace ScalarMultifractal.Typical.Fluctuations

/-- Quadratic growth against the exponentials. -/
private theorem exists_radius {K ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℝ, R ≤ |z| → K * (1 + z ^ 2) ≤ ε * (Real.exp z + Real.exp (-z)) := by
  have h1 : Tendsto (fun x : ℝ ↦ K * (x ^ 0 * Real.exp (-x) + x ^ 2 * Real.exp (-x))) atTop
    (𝓝 0) := by
    simpa using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).add
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2)).const_mul K
  obtain ⟨R, hR⟩ := eventually_atTop.1 (h1.eventually_le_const hε)
  refine ⟨max R 1, by positivity, fun z hz ↦ ?_⟩
  have h2 := hR |z| ((le_max_left _ _).trans hz)
  have h3 : Real.exp (-|z|) * Real.exp |z| = 1 := by rw [← Real.exp_add]; simp
  have h4 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos |z|).le
  have h5 : K * (|z| ^ 0 * Real.exp (-|z|) + |z| ^ 2 * Real.exp (-|z|)) * Real.exp |z| =
    K * (1 + z ^ 2) := by
    rw [pow_zero, sq_abs]
    linear_combination K * (1 + z ^ 2) * h3
  rw [h5] at h4
  refine h4.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
  rcases abs_cases z with h | h <;> rw [h.1] <;> linarith [Real.exp_pos z, Real.exp_pos (-z)]

/-- **Smooth approximation** of a continuous function of quadratic growth. -/
theorem exists_smooth_approx {F : ℝ → ℝ} (hF : Continuous F) {K : ℝ}
    (hK : ∀ z, |F z| ≤ K * (1 + z ^ 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f ∧
      ∀ z, |F z - f z| ≤ ε * (Real.exp z + Real.exp (-z)) := by
  obtain ⟨R, hR0, hR⟩ := exists_radius (K := K) (half_pos hε)
  have hE (z : ℝ) : 1 ≤ Real.exp z + Real.exp (-z) := by
    rcases le_total 0 z with h | h
    · linarith [Real.one_le_exp h, Real.exp_pos (-z)]
    · linarith [Real.one_le_exp (neg_nonneg.2 h), Real.exp_pos z]
  let b : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR0, by linarith⟩
  let b' : ContDiffBump (0 : ℝ) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  have hc : HasCompactSupport fun z ↦ b z * F z := b.hasCompactSupport.mul_right
  have hu := hc.uniformContinuous_of_continuous (b.continuous.mul hF)
  obtain ⟨G, hG, hG'⟩ := hu.exists_contDiff_dist_le (half_pos hε)
  refine ⟨fun z ↦ b' z * G z, b'.contDiff.mul hG, b'.hasCompactSupport.mul_right, fun z ↦ ?_⟩
  have h1 : |G z - b z * F z| ≤ ε / 2 := by
    have := (hG' z).le
    rwa [Real.dist_eq] at this
  have hEz := mul_le_mul_of_nonneg_left (hE z) (half_pos hε).le
  rcases le_or_gt |z| (R + 1) with h | h
  · have h2 : b' z = 1 :=
      b'.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff, Real.norm_eq_abs])
    have h3 : |b z * F z - F z| ≤ ε / 2 * (Real.exp z + Real.exp (-z)) := by
      rcases le_or_gt |z| R with h4 | h4
      · rw [b.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff, Real.norm_eq_abs]), one_mul,
          sub_self, abs_zero]
        linarith [half_pos hε]
      · have h5 : |b z - 1| ≤ 1 :=
          abs_le.2 ⟨by linarith [b.nonneg (x := z)], by linarith [b.le_one (x := z)]⟩
        rw [show b z * F z - F z = (b z - 1) * F z by ring, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) h5).trans ((hK z).trans (hR z h4.le))
    dsimp only
    rw [h2, one_mul, abs_sub_comm]
    linarith [abs_sub_le (G z) (b z * F z) (F z)]
  · have h2 : b z = 0 := b.zero_of_le_dist (by rw [Real.dist_0_eq_abs]; exact h.le)
    rw [h2, zero_mul, sub_zero] at h1
    have h3 : |b' z * G z| ≤ ε / 2 := by
      rw [abs_mul, abs_of_nonneg b'.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) b'.le_one).trans h1
    linarith [abs_sub (F z) (b' z * G z), (hK z).trans (hR z (by linarith))]

/-- The exponentials are integrable for the standard normal law. -/
theorem integrable_exp_add_exp_neg : Integrable (fun z ↦ Real.exp z + Real.exp (-z))
    (gaussianReal 0 1) := by
  have h1 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1
  have h2 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1)
  simp only [one_mul, neg_one_mul] at h1 h2
  exact h1.add h2

/-- A function of quadratic growth is integrable for the standard normal law. -/
theorem integrable_of_growth {F : ℝ → ℝ} (hF : Continuous F) {K : ℝ}
    (hK : ∀ z, |F z| ≤ K * (1 + z ^ 2)) :
    Integrable F (gaussianReal 0 1) := by
  have h1 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  exact (((integrable_const 1).add h1).const_mul K).mono' hF.aestronglyMeasurable
    (.of_forall fun z ↦ hK z)

end ScalarMultifractal.Typical.Fluctuations
