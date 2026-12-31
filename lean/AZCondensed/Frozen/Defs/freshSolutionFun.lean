module

public import AZCondensed.Frozen.Defs.freshSolutionZeroTrace

/-! # `freshSolutionFun` (Section 4) -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The fresh-shell response `v_{Q,g,e}` as a weak solution representative on `Q = z + □_m`. -/
def freshSolutionFun (M : ABKModel d) (z : Vec d) (m : ℤ) (g : ℕ)
    (ω : ℤ → ShellField d) (e : Vec d) : Vec d → ℝ :=
  fun x ↦ vecDot e x + ZeroTraceSobolev.toL2 (freshSolutionZeroTrace M z m g ω e) x

end

end AZCondensed
