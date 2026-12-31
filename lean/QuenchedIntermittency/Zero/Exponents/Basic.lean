module

public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import QuenchedIntermittency.Common.Rates.LogRate

/-! # Well-definedness of `ξ_p` and `μ_q`: the `EReal` bridge (`01-statements.tex:87–91`)

`IsInviscidExponent` and `IsDissipationExponent` state `N⁻¹ log₃ x_N → x` in `EReal`; *The
intermittent field* states `log₃ (x_N).toReal / N → x` in `ℝ`. This file turns the second into the
first when the sequence is eventually positive. -/

public section

open Filter Topology MeasureTheory Homogenization Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency.Zero

variable {d : ℕ}

/-- A positive real log rate forces `0 < x < ⊤`. -/
theorem qiexp_pos_of_logb_div_pos {x : ENNReal} {N : ℝ} (h : 0 < Real.logb 3 x.toReal / N) :
    0 < x ∧ x < ⊤ := by
  have hx : 0 < x.toReal := by
    by_contra hx
    have : x.toReal = 0 := le_antisymm (not_lt.1 hx) ENNReal.toReal_nonneg
    simp [this] at h
  exact ⟨ENNReal.toReal_pos_iff.1 hx |>.1, ENNReal.toReal_pos_iff.1 hx |>.2⟩

end QuenchedIntermittency.Zero
