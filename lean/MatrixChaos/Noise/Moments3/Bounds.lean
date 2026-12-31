module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Elementary `L^{p/2}` bookkeeping for the variance budgets of the cube moment estimate. -/

public section

open MeasureTheory
open scoped ENNReal

namespace MatrixChaos.Noise

/-- A nonnegative variable dominated by `c Y`, with `Y^{p/2}` integrable, is in `L^{p/2}` and
its `p/2`-norm (in the form `(∫ V^{p/2})^{2/p}`) is at most `c` times that of `Y`. -/
theorem memLp_and_integral_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V Y : Ω → ℝ} {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (hVm : AEStronglyMeasurable V P)
    (hV0 : ∀ ω, 0 ≤ V ω) (hY0 : ∀ ω, 0 ≤ Y ω) (hVY : ∀ᵐ ω ∂P, V ω ≤ c * Y ω)
    (hY : Integrable (fun ω => Y ω ^ (p / 2)) P) :
    MemLp V (ENNReal.ofReal (p / 2)) P ∧
      (∫ ω, V ω ^ (p / 2) ∂P) ^ (2 / p) ≤ c * (∫ ω, Y ω ^ (p / 2) ∂P) ^ (2 / p) := by
  have hq : 0 < p / 2 := by positivity
  have hle : ∀ᵐ ω ∂P, V ω ^ (p / 2) ≤ c ^ (p / 2) * Y ω ^ (p / 2) :=
    hVY.mono fun ω h => by
      rw [← Real.mul_rpow hc (hY0 ω)]
      exact Real.rpow_le_rpow (hV0 ω) h hq.le
  have hVq : AEStronglyMeasurable (fun ω => V ω ^ (p / 2)) P :=
    (Real.continuous_rpow_const hq.le).comp_aestronglyMeasurable hVm
  have hint : Integrable (fun ω => V ω ^ (p / 2)) P :=
    (hY.const_mul (c ^ (p / 2))).mono' hVq (hle.mono fun ω h => by
      rwa [Real.norm_of_nonneg (Real.rpow_nonneg (hV0 ω) _)])
  refine ⟨(integrable_norm_rpow_iff hVm (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top).1 ?_, ?_⟩
  · simpa only [Real.norm_of_nonneg (hV0 _), ENNReal.toReal_ofReal hq.le] using hint
  · have h1 : (∫ ω, V ω ^ (p / 2) ∂P) ≤ c ^ (p / 2) * ∫ ω, Y ω ^ (p / 2) ∂P := by
      rw [← integral_const_mul]
      exact integral_mono_ae hint (hY.const_mul _) hle
    refine (Real.rpow_le_rpow (integral_nonneg fun ω => Real.rpow_nonneg (hV0 ω) _) h1
      (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hc _) (integral_nonneg fun ω => Real.rpow_nonneg (hY0 ω) _),
      ← Real.rpow_mul hc]
    rw [show p / 2 * (2 / p) = 1 by field_simp, Real.rpow_one]

/-- The `p/2`-norm form of a moment bound `∫ Y^{p/2} ≤ b^{p/2} exp M`. -/
theorem rpow_integral_le_mul_exp {a b M p : ℝ} (hp : 0 < p) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (h : a ≤ b ^ (p / 2) * Real.exp M) : a ^ (2 / p) ≤ b * Real.exp (M * (2 / p)) := by
  refine (Real.rpow_le_rpow ha h (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hb _) (Real.exp_nonneg _), ← Real.rpow_mul hb,
    show p / 2 * (2 / p) = 1 by field_simp, Real.rpow_one, ← Real.exp_mul]

end MatrixChaos.Noise
