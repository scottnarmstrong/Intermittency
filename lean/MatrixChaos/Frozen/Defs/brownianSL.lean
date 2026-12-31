module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.eulerProductRight
public import MatrixChaos.Frozen.existsUnique_tendstoInL2_eulerProductRight

/-! # `brownianSL`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:77`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- The Brownian motion `𝐅_T` on `SL(d)` (Definition 2.4, `01-statements.tex:77`), driven by a
Brownian motion `G` on `sl(d)` with covariance `Ĉ`: the `L²(P)` limit of the dyadic Euler products
`(Id + Δ_0) ⋯ (Id + Δ_{N-1})`, chosen from `existsUnique_tendstoInL2_eulerProductRight`. -/
noncomputable def brownianSL (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (T : ℝ≥0) :
    Ω →ₘ[P] Matrix (Fin d) (Fin d) ℝ :=
  (existsUnique_tendstoInL2_eulerProductRight hG T).exists.choose

end MatrixChaos
