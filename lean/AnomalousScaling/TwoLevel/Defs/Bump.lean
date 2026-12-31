module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# The partition of unity on the line

AZ `sections/09-two-levels.tex:97`: a smooth nondecreasing `υ₀`, zero on `(-∞, 1/4]`, one on
`[3/4, ∞)`, with `υ₀' ≤ 4`, and the bump `υ` built from it, which is smooth, vanishes outside
`[-3/4, 3/4]` and satisfies `∑_{x ∈ ℤ} υ(t - x) = 1`. Here `υ₀` is the average of the smooth step
`Real.smoothTransition (4u + 1/2)` over `u ∈ [t - 5/8, t - 3/8]`.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace AnomalousScaling.TwoLevel

private noncomputable def upsilonStep (u : ℝ) : ℝ := Real.smoothTransition (4 * u + 1 / 2)

private theorem continuous_upsilonStep : Continuous upsilonStep :=
  Real.smoothTransition.continuous.comp (by fun_prop)

private noncomputable def upsilonPrim (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..x, upsilonStep u

private theorem hasDerivAt_upsilonPrim (x : ℝ) :
    HasDerivAt upsilonPrim (upsilonStep x) x :=
  continuous_upsilonStep.integral_hasStrictDerivAt 0 x |>.hasDerivAt

private theorem contDiff_upsilonPrim : ContDiff ℝ ∞ upsilonPrim := by
  refine contDiff_infty_iff_deriv.2 ⟨fun x ↦ (hasDerivAt_upsilonPrim x).differentiableAt, ?_⟩
  rw [funext fun x ↦ (hasDerivAt_upsilonPrim x).deriv]
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The step `υ₀`. -/
noncomputable def upsilonZero (t : ℝ) : ℝ := 4 * (upsilonPrim (t - 3 / 8) - upsilonPrim (t - 5 / 8))

theorem contDiff_upsilonZero : ContDiff ℝ ∞ upsilonZero :=
  contDiff_const.mul ((contDiff_upsilonPrim.comp (contDiff_id.sub contDiff_const)).sub
    (contDiff_upsilonPrim.comp (contDiff_id.sub contDiff_const)))

private theorem hasDerivAt_upsilonZero (t : ℝ) :
    HasDerivAt upsilonZero (4 * (upsilonStep (t - 3 / 8) - upsilonStep (t - 5 / 8))) t :=
  (((hasDerivAt_upsilonPrim _).comp_sub_const t _).sub
    ((hasDerivAt_upsilonPrim _).comp_sub_const t _)).const_mul 4

theorem deriv_upsilonZero_le (t : ℝ) : deriv upsilonZero t ≤ 4 := by
  rw [(hasDerivAt_upsilonZero t).deriv]
  have h1 : upsilonStep (t - 3 / 8) ≤ 1 := Real.smoothTransition.le_one _
  have h2 : 0 ≤ upsilonStep (t - 5 / 8) := Real.smoothTransition.nonneg _
  linarith only [h1, h2]

theorem monotone_upsilonZero : Monotone upsilonZero := by
  refine monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_upsilonZero t).differentiableAt)
    fun t ↦ ?_
  rw [(hasDerivAt_upsilonZero t).deriv]
  have h : upsilonStep (t - 5 / 8) ≤ upsilonStep (t - 3 / 8) :=
    Real.smoothTransition.monotone (by linarith)
  linarith only [h]

private theorem upsilonZero_eq_integral (t : ℝ) :
    upsilonZero t = 4 * ∫ u in (t - 5 / 8)..(t - 3 / 8), upsilonStep u := by
  rw [upsilonZero, upsilonPrim, upsilonPrim, intervalIntegral.integral_interval_sub_left
    (continuous_upsilonStep.intervalIntegrable _ _)
    (continuous_upsilonStep.intervalIntegrable _ _)]

theorem upsilonZero_of_le {t : ℝ} (ht : t ≤ 1 / 4) : upsilonZero t = 0 := by
  have h : Set.EqOn upsilonStep (fun _ ↦ 0) (Set.uIcc (t - 5 / 8) (t - 3 / 8)) := fun u hu ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hu
    exact Real.smoothTransition.zero_of_nonpos (by linarith [hu.2])
  rw [upsilonZero_eq_integral, intervalIntegral.integral_congr h,
    intervalIntegral.integral_zero, mul_zero]

theorem upsilonZero_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : upsilonZero t = 1 := by
  have h : Set.EqOn upsilonStep (fun _ ↦ 1) (Set.uIcc (t - 5 / 8) (t - 3 / 8)) := fun u hu ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hu
    exact Real.smoothTransition.one_of_one_le (by linarith [hu.1])
  rw [upsilonZero_eq_integral, intervalIntegral.integral_congr h,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The bump `υ`: `υ₀(1 + t)` on `[-1, 0]`, `1 - υ₀(t)` on `[0, 1]`, zero for `|t| ≥ 1`. -/
noncomputable def upsilon (t : ℝ) : ℝ := upsilonZero (1 + t) - upsilonZero t

theorem upsilon_of_nonpos {t : ℝ} (ht : t ≤ 0) : upsilon t = upsilonZero (1 + t) := by
  rw [upsilon, upsilonZero_of_le (t := t) (by linarith), sub_zero]

theorem upsilon_of_nonneg {t : ℝ} (ht : 0 ≤ t) : upsilon t = 1 - upsilonZero t := by
  rw [upsilon, upsilonZero_of_ge (t := 1 + t) (by linarith)]

theorem contDiff_upsilon : ContDiff ℝ ∞ upsilon :=
  (contDiff_upsilonZero.comp (contDiff_const.add contDiff_id)).sub contDiff_upsilonZero

theorem upsilon_nonneg (t : ℝ) : 0 ≤ upsilon t :=
  sub_nonneg.2 (monotone_upsilonZero (by linarith))

/-- `υ` vanishes outside `[-3/4, 3/4]`. -/
theorem upsilon_eq_zero {t : ℝ} (ht : 3 / 4 ≤ |t|) : upsilon t = 0 := by
  rcases le_abs.1 ht with h | h
  · rw [upsilon_of_nonneg (by linarith), upsilonZero_of_ge h, sub_self]
  · rw [upsilon_of_nonpos (by linarith), upsilonZero_of_le (by linarith)]

theorem upsilon_sub_intCast_eq_zero {t : ℝ} {x : ℤ} (hx : x ∉ Finset.Ico ⌊t⌋ (⌊t⌋ + 2)) :
    upsilon (t - x) = 0 := by
  refine upsilon_eq_zero (le_abs.2 ?_)
  rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hx
  rcases hx with h | h
  · have : (x : ℝ) + 1 ≤ ⌊t⌋ := by exact_mod_cast h
    exact Or.inl (by linarith [Int.floor_le t])
  · have : (⌊t⌋ : ℝ) + 2 ≤ x := by exact_mod_cast h
    exact Or.inr (by linarith [Int.lt_floor_add_one t])

theorem sum_upsilon_sub (t : ℝ) :
    ∑ x ∈ Finset.Ico ⌊t⌋ (⌊t⌋ + 2), upsilon (t - x) = 1 := by
  have h : Finset.Ico ⌊t⌋ (⌊t⌋ + 2) = {⌊t⌋, ⌊t⌋ + 1} := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    lia
  rw [h, Finset.sum_pair (by lia), upsilon_of_nonneg (sub_nonneg.2 (Int.floor_le t)),
    upsilon_of_nonpos (by push_cast; linarith [Int.lt_floor_add_one t])]
  push_cast
  rw [show 1 + (t - ((⌊t⌋ : ℝ) + 1)) = t - ⌊t⌋ by ring]
  ring

end AnomalousScaling.TwoLevel
