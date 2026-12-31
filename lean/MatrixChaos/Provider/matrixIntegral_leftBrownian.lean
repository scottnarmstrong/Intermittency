module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.matrixIntegral
public import MatrixChaos.Frozen.Defs.tensorC
import MatrixChaos.Frozen.leftBrownian_spec
import MatrixChaos.Brownian.Moments.Dyadic

/-! Proof of `MatrixChaos.matrixIntegral_leftBrownian`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

variable {σS2 σΩ2 : ℝ}

theorem matrixIntegral_leftBrownian (hd : 2 ≤ d) (_hS : 0 ≤ σS2) (_hΩ : 0 ≤ σΩ2)
    (_hne : (σS2, σΩ2) ≠ (0, 0)) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (t : ℝ≥0) :
    (∀ i j, Integrable (fun ω => leftBrownian hG β t ω i j) P) ∧
      matrixIntegral P (leftBrownian hG β t) = 1 ∧
      (∀ i j, Integrable (fun ω => (leftBrownian hG β t ω * (leftBrownian hG β t ω)ᵀ) i j) P) ∧
      matrixIntegral P (fun ω => leftBrownian hG β t ω * (leftBrownian hG β t ω)ᵀ) =
        Real.exp (β ^ 2 * tensorC σS2 σΩ2 * t) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  exact hG.matrixIntegral_dyadicLimit hd β t (leftBrownian_spec hG β t).1

end MatrixChaos.Provider
