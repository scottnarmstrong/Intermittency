module

import MatrixChaos.Provider.exists_isContinuousVersion_leftBrownian
public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.leftBrownian

/-! # `exists_isContinuousVersion_leftBrownian`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:82`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- `𝐇` has a version with continuous paths (the solution of (e.bm) is continuous). -/
theorem exists_isContinuousVersion_leftBrownian (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) :
    ∃ Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ, IsContinuousVersion P Y (leftBrownian hG β) :=
  by exact MatrixChaos.Provider.exists_isContinuousVersion_leftBrownian hG β

end MatrixChaos
