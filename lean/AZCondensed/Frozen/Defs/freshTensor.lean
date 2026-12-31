module

public import AZCondensed.Frozen.Defs.freshSolutionZeroTrace

/-! # `freshTensor` (Section 4)

The defining gradient formula, component by component. -/

@[expose] public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form

namespace AZCondensed

variable {d : ℕ}

/-- The field `T_{Q,g}` for `Q = z + □_m`, with entries
`(T_{Q,g})_{ij} = ∂ᵢ(v_{Q,g,e_j} - ℓ_{e_j})`, the defining formula of Section 4 at the coordinate
vector `e_j`. The spatial function represents the weak gradients on `Q`. -/
noncomputable def freshTensor (M : ABKModel d) (z : Vec d) (m : ℤ) (g : ℕ)
    (ω : ℤ → ShellField d) : Vec d → Mat d :=
  fun y i j ↦ hilbertVectorL2ToVectorL2
    (ZeroTraceSobolev.gradient (freshSolutionZeroTrace M z m g ω (Pi.single j 1))) y i

end AZCondensed
