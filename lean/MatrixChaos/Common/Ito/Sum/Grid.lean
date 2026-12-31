module

public import MatrixChaos.Frozen.Defs.stochSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-! # Uniform refinement of stochastic Riemann sums -/

public section
open scoped NNReal
open Finset Matrix

namespace MatrixChaos
variable {d : ℕ} {Ω : Type*}
  (B Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)


/-- At parameter zero, the right-integrand sum uses the left endpoint in every step. -/
theorem stochSum_zero_one_left (t : ℝ≥0) (N : ℕ) (ω : Ω) :
    stochSum 0 B (fun _ _ => 1) Z 0 t N ω =
      ∑ k ∈ range N, (B ((k + 1) * t / N) ω - B (k * t / N) ω) * Z (k * t / N) ω := by
  simp only [stochSum, tsub_zero, zero_add, one_smul, zero_smul, add_zero, one_mul]


end MatrixChaos
