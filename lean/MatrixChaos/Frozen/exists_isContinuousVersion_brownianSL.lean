module

import MatrixChaos.Provider.exists_isContinuousVersion_brownianSL
public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL

/-! # `exists_isContinuousVersion_brownianSL`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:77`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- `𝐅` has a version with continuous paths (the solution of (e.bm) is continuous). -/
theorem exists_isContinuousVersion_brownianSL (hG : IsSlBrownian P G (1 / 2) (1 / 2)) :
    ∃ Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ, IsContinuousVersion P Y (brownianSL hG) :=
  by exact MatrixChaos.Provider.exists_isContinuousVersion_brownianSL hG

end MatrixChaos
