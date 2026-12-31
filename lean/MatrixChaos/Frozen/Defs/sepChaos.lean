module

public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.eulerProduct
public import MatrixChaos.Frozen.existsUnique_tendstoInL2_sepChaos

/-! # `sepChaos`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:337-341`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The separable ordered chaos `E_t(x)` (Definition 4.2, (e.sep)) with coupling `β`: the `L²(P)` limit of the
dyadic Euler products of `β X_·(x)` on `[0, t]`, chosen from `existsUnique_tendstoInL2_sepChaos`. -/
noncomputable def sepChaos (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) : Ω →ₘ[P] Matrix (Fin d) (Fin d) ℝ :=
  (existsUnique_tendstoInL2_sepChaos hX β t x).exists.choose

end MatrixChaos
