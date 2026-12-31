module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.eulerProduct
public import MatrixChaos.Frozen.existsUnique_tendstoInL2_eulerProduct

/-! # `leftBrownian`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:82`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- The left Brownian motion `𝐇_T` with covariance `𝖢(σ_S², σ_Ω²)` and coupling `β`
(Definition 2.4, `01-statements.tex:82`), driven by `G`: the `L²(P)` limit of the dyadic Euler
products, chosen from `existsUnique_tendstoInL2_eulerProduct`. -/
noncomputable def leftBrownian (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (T : ℝ≥0) :
    Ω →ₘ[P] Matrix (Fin d) (Fin d) ℝ :=
  (existsUnique_tendstoInL2_eulerProduct hG β T).exists.choose

end MatrixChaos
