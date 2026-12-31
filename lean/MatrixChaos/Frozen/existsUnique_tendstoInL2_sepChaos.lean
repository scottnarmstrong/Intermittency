module

import MatrixChaos.Provider.existsUnique_tendstoInL2_sepChaos
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.eulerProduct
public import MatrixChaos.Frozen.Defs.IsSepNoise

/-! # `existsUnique_tendstoInL2_sepChaos`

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

/-- Well-definedness of the separable ordered chaos (Remark 5.6): for each `x` and `t`, the Euler products of
`β X_·(x)` over the dyadic partitions of `[0, t]` converge in `L²(P)`, and the limit is unique modulo `P`-null
sets. -/
theorem existsUnique_tendstoInL2_sepChaos (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃! L : Ω →ₘ[P] Matrix (Fin d) (Fin d) ℝ,
      TendstoInL2 P (fun n : ℕ => eulerProduct (fun s ω => X s ω x) β t (2 ^ n)) atTop L :=
  by exact MatrixChaos.Provider.existsUnique_tendstoInL2_sepChaos hX β t x

end MatrixChaos
