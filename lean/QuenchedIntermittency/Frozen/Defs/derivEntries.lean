module

public import QuenchedIntermittency.Frozen.Defs.matEntries

/-! # `derivEntries`

Source: *Quenched intermittency*, `sections/01-statements.tex:169-174`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- The partial derivatives `L ↦ (L(e_l)_{ik})_{l,i,k}` of a derivative `L : ℝ^d →L Mat d`, as a
continuous linear map (evaluation at `e_l` is continuous for the topology of `ℝ^d →L Mat d`). -/
@[expose] def derivEntries (d : ℕ) :
    (Vec d →L[ℝ] Mat d) →L[ℝ] (Fin d → Fin d → Fin d → ℝ) where
  toFun L := fun l ↦ matEntries d (L (Pi.single l 1))
  map_add' L L' := by funext l; simp
  map_smul' c L := by
    funext l; simp only [RingHom.id_apply]; rfl
  cont := continuous_pi fun l ↦ (matEntries d).continuous.comp
    (continuous_eval_const (Pi.single l 1))

end

end QuenchedIntermittency
