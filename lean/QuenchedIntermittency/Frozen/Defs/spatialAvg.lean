module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.neZero_of_model
public import IntermittentField.Frozen.Defs.cubeMatrix

/-! # `spatialAvg`

Source: *Quenched intermittency*, `sections/01-statements.tex:49-54`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- The spatial average `X_{m,n}(p;ξ) = ⨍_{Q ∈ 𝒞_n(□_{m−2})} |𝔹_Q ξ|^p` at the viscosity
`ν = M.nu > 0` (Definition 2.3, `01-statements.tex:49–54`), for the realization `ω`; `𝔹_Q = 𝔹_{□_m,Q}` is *The
intermittent field*'s `cubeMatrix` (`01-statements.tex:33–35`). -/
@[expose] def spatialAvg (M : ABKModel d) (p : ℝ) (m n : ℤ) (_hl : n + 2 ≤ m) (ξ : Vec d)
    (ω : ℤ → ShellField d) : ℝ :=
  haveI := neZero_of_model M
  cellAvg (cellIndex d n (m - 2)) fun y ↦
    Book.Ch02.vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ) ^ p

end

end QuenchedIntermittency
