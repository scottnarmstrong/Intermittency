module

import MatrixChaos.Provider.brownianSL_spec
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.eulerProductRight

/-! # `brownianSL_spec`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:77`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- Characterization of `brownianSL`: it is the `L²(P)` limit of the dyadic Euler products in
the opposite order, and the only one. -/
theorem brownianSL_spec (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (T : ℝ≥0) :
    TendstoInL2 P (fun n : ℕ => eulerProductRight G T (2 ^ n)) atTop (brownianSL hG T) ∧
      ∀ L : Ω →ₘ[P] Matrix (Fin d) (Fin d) ℝ,
        TendstoInL2 P (fun n : ℕ => eulerProductRight G T (2 ^ n)) atTop L →
          L = brownianSL hG T :=
  by exact MatrixChaos.Provider.brownianSL_spec hG T

end MatrixChaos
