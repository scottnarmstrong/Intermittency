module

import MatrixChaos.Provider.matrixIntegral_brownianSL
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.matrixIntegral

/-! # `matrixIntegral_brownianSL`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:89`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 2.5(i): `E[𝐅_t] = Id`. -/
theorem matrixIntegral_brownianSL (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (t : ℝ≥0) :
    (∀ i j, Integrable (fun ω => brownianSL hG t ω i j) P) ∧
      matrixIntegral P (brownianSL hG t) = 1 :=
  by exact MatrixChaos.Provider.matrixIntegral_brownianSL hd hG t

end MatrixChaos
