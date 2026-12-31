module

public import IntermittentField.Frozen.Defs.shellResponse

/-! # `IsShellResponseC1`

Source: *The intermittent field*, `sections/01-statements.tex:412-414, sections/10-second.tex:59-72,
sections/10-second.tex:88-89`. -/

public section

open MeasureTheory Homogenization Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `g` is the `C¹(D̄)` representative of `shellResponse F`: `g ∈ C¹(D̄)` (Mathlib's `ContDiffOn` on
the closed cube: `C¹` inside, with the derivative continuous up to the boundary), `g = shellResponse F`
a.e. on `D`, and `g = 0` off `D̄`. -/
@[expose] def IsShellResponseC1 [NeZero d] (F : Vec d → Vec d) (g : Vec d → ℝ) : Prop :=
  ContDiffOn ℝ 1 g (closure (cube (0 : Vec d) 0)) ∧
    g =ᵐ[volume.restrict (cube (0 : Vec d) 0)] shellResponse F ∧
    ∀ x ∉ closure (cube (0 : Vec d) 0), g x = 0

end

end IntermittentField
