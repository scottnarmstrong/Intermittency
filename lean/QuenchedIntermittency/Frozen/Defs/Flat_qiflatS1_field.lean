module

public import QuenchedIntermittency.Frozen.Defs.Flat_instCoeFunSubtypeQiHolderSpaceElemForallFinRealQiholder_DbarHDivOfNatMemSubmoduleQiLittleHolderForall
public import QuenchedIntermittency.Frozen.Defs.Flat_qiflatS1_clamp

/-! # `Flat.qiflatS1_field`

Source: *Quenched intermittency*, `sections/07-flat.tex:31-38`. -/

public noncomputable section

namespace QuenchedIntermittency.Flat

variable {d : ℕ}

/-- The extension of `g ∈ X^d` to `ℝ^d` by the nearest-point retraction onto `D̄`. -/
@[expose] def qiflatS1_field (g : Fin d → qiLittleHolder d) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ g i (qiflatS1_clamp x)

end QuenchedIntermittency.Flat
