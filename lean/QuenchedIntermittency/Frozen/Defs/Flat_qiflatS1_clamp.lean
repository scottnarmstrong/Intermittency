module

public import Mathlib.Analysis.Normed.Ring.Basic
public import QuenchedIntermittency.Frozen.Defs.Flat_qiholder_Dbar

/-! # `Flat.qiflatS1_clamp`

Source: *Quenched intermittency*, `sections/07-flat.tex:31-38`. -/

public noncomputable section

namespace QuenchedIntermittency.Flat

variable {d : ℕ}

/-- The nearest-point retraction of `ℝ^d` onto the cube `D̄ = [-1/2, 1/2]^d`. -/
@[expose] def qiflatS1_clamp (x : Fin d → ℝ) : qiholder_Dbar d :=
  ⟨fun i ↦ max (-(1 / 2)) (min (1 / 2) (x i)), by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · exact le_max_left _ _
    · exact max_le (by norm_num) ((min_le_left _ _))⟩

end QuenchedIntermittency.Flat
