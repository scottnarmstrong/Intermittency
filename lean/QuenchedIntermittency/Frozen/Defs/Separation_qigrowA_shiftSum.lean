module

public import QuenchedIntermittency.Frozen.Defs.Separation_qicm_shellShift

/-! # `Separation.qigrowA_shiftSum`

Source: *Quenched intermittency*, `sections/08-separation.tex:59-60, sections/08-separation.tex:66`. -/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling

namespace QuenchedIntermittency.Separation

variable {d : ℕ}

/-- The sum of the shifts at the active shell indices in `I`. For the prefix
ending at step `j`, take `I = qigrowA_prefix n m Ls Ds j`. -/
@[expose] noncomputable def qigrowA_shiftSum
    (γ : ℝ) (f : ShellField d) (K : ℝ) (I : Finset ℤ) (x : Vec d) : Mat d :=
  ∑ k ∈ I, qicm_shellShift γ f K I k x

end QuenchedIntermittency.Separation
