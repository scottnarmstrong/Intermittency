module

public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.cube

/-! # `Separation.qibTilde`

Source: *Quenched intermittency*, `sections/08-separation.tex:12, sections/08-separation.tex:29`. -/

public section

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency.Separation

variable {d : ℕ}

/-- The field `ã = a_m - (k_m - k_r)_{□_r}` of 08:17. -/
@[expose] noncomputable def qibTilde (ν : ℝ) (ω : ℤ → ShellField d) (m r : ℤ) : CoeffField d :=
  fun y ↦ coeffField ν m ω y -
    volumeAverageMat (cube 0 r) (fun z ↦ coeffField ν m ω z - coeffField ν r ω z)

end QuenchedIntermittency.Separation
