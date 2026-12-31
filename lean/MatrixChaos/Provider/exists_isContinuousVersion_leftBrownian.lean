module

public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.leftBrownian
import MatrixChaos.Brownian.Api.Basic
import MatrixChaos.Brownian.Cont.Version
import MatrixChaos.Common.Euler.Defs.Brownian
import MatrixChaos.Common.Euler.Defs.Product
import MatrixChaos.Frozen.leftBrownian_spec

/-! Proof of `MatrixChaos.exists_isContinuousVersion_leftBrownian`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- `𝐇` has a version with continuous paths (the solution of (e.bm) is continuous). -/
theorem exists_isContinuousVersion_leftBrownian (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) :
    ∃ Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ, IsContinuousVersion P Y (leftBrownian hG β) := by
  exact Brownian.exists_continuousVersion_of_dyadicLimit (B := fun t ω => β • G t ω)
    (fun s Λ => by simpa only [smul_sub] using (hG.shift s).isEulerDriver β Λ)
    (fun t => by simpa only [eulerProduct_eq_eulerProd] using (leftBrownian_spec hG β t).1)

end MatrixChaos.Provider
