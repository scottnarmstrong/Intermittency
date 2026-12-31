module

public import Mathlib.Data.Int.Interval
public import QuenchedIntermittency.Frozen.Defs.Separation_qigrowA_index

/-! # `Separation.qigrowA_prefix`

Source: *Quenched intermittency*, `sections/08-separation.tex:57-60, sections/08-separation.tex:77`. -/

public section

namespace QuenchedIntermittency.Separation

/-- All the active shell indices through step `j`. -/
@[expose] def qigrowA_prefix (n m Ls Ds j : ℤ) : Finset ℤ :=
  (Finset.Icc 1 j).image (qigrowA_index n m Ls Ds)

end QuenchedIntermittency.Separation
