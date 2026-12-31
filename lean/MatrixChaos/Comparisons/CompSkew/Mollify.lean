module

public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Separation.Hausdorff

/-! # Mollifiers: a continuous function integrating to zero against all mollifiers vanishes

`sections/11-pf-comparisons.tex:46`: the functions `n^d ζ(n(· - q))`, `q ∈ ℚ^d`, `n ≥ 1`, are
replaced by normalised bumps centred at the points of a countable dense set.
-/

public section

open MeasureTheory Metric Filter Topology

namespace MatrixChaos

variable {d : ℕ}

/-- The normalised smooth bump of radius `1/(n+1)` centred at `c`, as a test function. -/
@[expose] noncomputable def mollifier (n : ℕ) (c : EuclideanSpace ℝ (Fin d)) :
    TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ :=
  let b : ContDiffBump c := ⟨1 / (2 * (n + 1)), 1 / (n + 1), by positivity,
    by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith⟩
  ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, Set.subset_univ _⟩

theorem mollifier_nonneg (n : ℕ) (c x : EuclideanSpace ℝ (Fin d)) : 0 ≤ mollifier n c x :=
  ContDiffBump.nonneg_normed _ _

theorem integral_mollifier (n : ℕ) (c : EuclideanSpace ℝ (Fin d)) :
    ∫ x, mollifier n c x = 1 :=
  ContDiffBump.integral_normed _

theorem mollifier_eq_zero (n : ℕ) (c x : EuclideanSpace ℝ (Fin d))
    (hx : 1 / ((n : ℝ) + 1) ≤ dist x c) : mollifier n c x = 0 := by
  by_contra h
  have := (ContDiffBump.support_normed_eq (μ := volume) (f := (⟨1 / (2 * (n + 1)), 1 / (n + 1),
    by positivity, by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith⟩ :
      ContDiffBump c)) ▸ (Function.mem_support.2 h : x ∈ Function.support (mollifier n c)))
  exact absurd (mem_ball.1 this) (not_lt.2 hx)

theorem continuous_mollifier (n : ℕ) (c : EuclideanSpace ℝ (Fin d)) :
    Continuous (mollifier n c) :=
  (mollifier n c).continuous

theorem integrable_mollifier (n : ℕ) (c : EuclideanSpace ℝ (Fin d)) :
    Integrable (mollifier n c) :=
  (continuous_mollifier n c).integrable_of_hasCompactSupport (mollifier n c).hasCompactSupport

/-- A continuous function with `∫ mollifier n c · u = 0` for all `n` vanishes at `c`. -/
theorem eq_zero_of_integral_mollifier {u : EuclideanSpace ℝ (Fin d) → ℝ} {c : EuclideanSpace ℝ (Fin d)}
    (hu : Continuous u) (h : ∀ n : ℕ, ∫ x, mollifier n c x * u x = 0) : u c = 0 := by
  refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨δ, hδ, hδu⟩ := Metric.continuousAt_iff.1 hu.continuousAt ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hm : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, Continuous g →
      Integrable (fun x => mollifier n c x * g x) := fun g hg =>
    ((continuous_mollifier n c).mul hg).integrable_of_hasCompactSupport
      (mollifier n c).hasCompactSupport.mul_right
  have h1 : ∫ x, mollifier n c x * (u x - u c) = - u c := by
    simp_rw [mul_sub]
    rw [integral_sub (hm u hu) (hm _ continuous_const), integral_mul_const, integral_mollifier,
      h n]
    ring
  have h2 : ‖∫ x, mollifier n c x * (u x - u c)‖ ≤ ∫ x, ε * mollifier n c x := by
    refine norm_integral_le_of_norm_le ((integrable_mollifier n c).const_mul ε)
      (ae_of_all _ fun x => ?_)
    by_cases hx : 1 / ((n : ℝ) + 1) ≤ dist x c
    · simp [mollifier_eq_zero n c x hx]
    · rw [norm_mul, Real.norm_of_nonneg (mollifier_nonneg _ _ _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hδu ((not_le.1 hx).trans hn)).le (mollifier_nonneg _ _ _)
  rw [h1, norm_neg, integral_const_mul, integral_mollifier, mul_one, Real.norm_eq_abs] at h2
  linarith

end MatrixChaos
