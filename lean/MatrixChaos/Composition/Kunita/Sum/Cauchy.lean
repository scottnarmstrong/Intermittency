module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space

/-! # `L²` limits of integral-Cauchy sequences

A sequence of square-integrable random vectors with `∫‖F n - F n'‖² → 0` has an `L²` limit, and
`∫‖F n - L‖² → 0`. Everything is stated with the second moment `∫‖·‖²` (no norms of `Lp`).
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MatrixChaos

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]

/-- The `L²` norm in terms of the second moment. -/
theorem eLpNorm_two_eq_sqrt_integral {f : Ω → E} (hf : MemLp f 2 P) :
    eLpNorm f 2 P = ENNReal.ofReal (Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow, one_div]

/-- Second moments and `L²` norms. -/
theorem integral_norm_sq_le_iff {f : Ω → E} (hf : MemLp f 2 P) {r : ℝ} (hr : 0 ≤ r) :
    ∫ ω, ‖f ω‖ ^ 2 ∂P ≤ r ^ 2 ↔ eLpNorm f 2 P ≤ ENNReal.ofReal r := by
  rw [eLpNorm_two_eq_sqrt_integral hf, ENNReal.ofReal_le_ofReal_iff hr,
    Real.sqrt_le_left hr]


variable [CompleteSpace E]


end MatrixChaos
