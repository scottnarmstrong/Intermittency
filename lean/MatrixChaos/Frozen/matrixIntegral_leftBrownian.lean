module

import MatrixChaos.Provider.matrixIntegral_leftBrownian
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.matrixIntegral
public import MatrixChaos.Frozen.Defs.tensorC

/-! # `matrixIntegral_leftBrownian`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:95`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

variable {σS2 σΩ2 : ℝ}

/-- Proposition 2.5(iii): `E[𝐇_t] = Id` and `E[𝐇_t 𝐇_tᵗ] = e^{β² c(𝖢) t} Id`. -/
theorem matrixIntegral_leftBrownian (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (t : ℝ≥0) :
    (∀ i j, Integrable (fun ω => leftBrownian hG β t ω i j) P) ∧
      matrixIntegral P (leftBrownian hG β t) = 1 ∧
      (∀ i j, Integrable (fun ω => (leftBrownian hG β t ω * (leftBrownian hG β t ω)ᵀ) i j) P) ∧
      matrixIntegral P (fun ω => leftBrownian hG β t ω * (leftBrownian hG β t ω)ᵀ) =
        Real.exp (β ^ 2 * tensorC σS2 σΩ2 * t) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  by exact MatrixChaos.Provider.matrixIntegral_leftBrownian hd hS hΩ hne hG β t

end MatrixChaos
