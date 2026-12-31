module

public import QuenchedIntermittency.Frozen.Defs.C2Triple
public import QuenchedIntermittency.Frozen.Defs.derivEntries

/-! # `restrictShellTriple`

Source: *Quenched intermittency*, `sections/01-statements.tex:169-174`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- The triple `(j, ∂j, ∂²j)` of a shell `j ∈ 𝒥` on `D̄`: its value, partial derivatives
`∂_l j = Dj(e_l)` and second partial derivatives `∂_m ∂_l j = D²j(e_m)(e_l)`, entrywise. -/
@[expose] def restrictShellTriple (j : ShellField d) : C2Triple d :=
  (⟨fun x ↦ matEntries d (j.val.1 x),
      (matEntries d).continuous.comp (j.val.1.continuous.comp continuous_subtype_val)⟩,
    ⟨fun x ↦ derivEntries d (j.val.2.1 x),
      (derivEntries d).continuous.comp (j.val.2.1.continuous.comp continuous_subtype_val)⟩,
    ⟨fun x l m ↦ derivEntries d (j.val.2.2 x (Pi.single m 1)) l,
      continuous_pi fun l ↦ continuous_pi fun m ↦ (continuous_apply l).comp
        ((derivEntries d).continuous.comp ((continuous_eval_const
          (Pi.single m 1)).comp (j.val.2.2.continuous.comp continuous_subtype_val)))⟩)

end

end QuenchedIntermittency
