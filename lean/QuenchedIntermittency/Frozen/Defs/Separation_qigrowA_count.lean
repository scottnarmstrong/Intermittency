module

public import Mathlib.Data.Int.Notation

/-! # `Separation.qigrowA_count`

Source: *Quenched intermittency*, `sections/08-separation.tex:57-60, sections/08-separation.tex:77`. -/

public section

namespace QuenchedIntermittency.Separation

/-- The number of active shells in (e.sep.scales). -/
@[expose] def qigrowA_count (n m Ls Ds : ℤ) : ℤ :=
  (m - n - Ls - 2) / Ds

end QuenchedIntermittency.Separation
