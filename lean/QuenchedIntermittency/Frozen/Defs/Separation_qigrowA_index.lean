module

public import QuenchedIntermittency.Frozen.Defs.Separation_qigrowA_count

/-! # `Separation.qigrowA_index`

Source: *Quenched intermittency*, `sections/08-separation.tex:57-60, sections/08-separation.tex:77`. -/

public section

namespace QuenchedIntermittency.Separation

/-- The shell index `k_j` in (e.sep.scales), also used at `j = 0` for the
first observation cube. -/
@[expose] def qigrowA_index (n m Ls Ds j : ℤ) : ℤ :=
  m - 2 - Ls - (qigrowA_count n m Ls Ds - j) * Ds

end QuenchedIntermittency.Separation
