module

import MatrixChaos.Provider.existsUnique_tendstoInL2_eulerProduct
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.eulerProduct

/-! # `existsUnique_tendstoInL2_eulerProduct`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:96-100`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- Well-definedness of `𝐇_T` (Proposition 2.5(iv)): for a Brownian motion `G` on `sl(d)`, the Euler
products of `β G` over the dyadic partitions of `[0, T]` converge in `L²(P)`, and the limit is
unique modulo `P`-null sets. -/
theorem existsUnique_tendstoInL2_eulerProduct (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    (T : ℝ≥0) :
    ∃! L : Ω →ₘ[P] Matrix (Fin d) (Fin d) ℝ,
      TendstoInL2 P (fun n : ℕ => eulerProduct G β T (2 ^ n)) atTop L :=
  by exact MatrixChaos.Provider.existsUnique_tendstoInL2_eulerProduct hG β T

end MatrixChaos
