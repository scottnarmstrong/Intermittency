module

import MatrixChaos.Provider.leftBrownian_spec
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.eulerProduct

/-! # `leftBrownian_spec`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:82`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- Characterization of `leftBrownian`: it is the `L²(P)` limit of the dyadic Euler products,
and the only one. -/
theorem leftBrownian_spec (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (T : ℝ≥0) :
    TendstoInL2 P (fun n : ℕ => eulerProduct G β T (2 ^ n)) atTop (leftBrownian hG β T) ∧
      ∀ L : Ω →ₘ[P] Matrix (Fin d) (Fin d) ℝ,
        TendstoInL2 P (fun n : ℕ => eulerProduct G β T (2 ^ n)) atTop L →
          L = leftBrownian hG β T :=
  by exact MatrixChaos.Provider.leftBrownian_spec hG β T

end MatrixChaos
