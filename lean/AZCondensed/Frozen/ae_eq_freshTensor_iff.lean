module

import AZCondensed.Provider.ae_eq_freshTensor_iff
public import AZCondensed.Frozen.Defs.freshTensor

/-! # `ae_eq_freshTensor_iff` (Section 4)

Characterization of the fresh tensor by its action on every loading, with uniqueness
up to almost-everywhere equality on the cube. -/

@[expose] public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace AZCondensed

variable {d : ℕ}

/-- The tensor `T_{Q,g}` is characterized by `T_{Q,g} e = ∇v_{Q,g,e} - e`
for every `e`, almost everywhere in `Q = z + □_m`. -/
theorem ae_eq_freshTensor_iff (M : ABKModel d) (z : Vec d) (m : ℤ) (g : ℕ)
    (ω : ℤ → ShellField d) (S : Vec d → Mat d) :
    S =ᵐ[volume.restrict (cube z m)] freshTensor M z m g ω ↔
      ∀ e : Vec d, ∀ᵐ y ∂volume.restrict (cube z m), matVecMul (S y) e =
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient
          (freshSolutionZeroTrace M z m g ω e)) y :=
  by exact AZCondensed.Provider.ae_eq_freshTensor_iff M z m g ω S

end AZCondensed
