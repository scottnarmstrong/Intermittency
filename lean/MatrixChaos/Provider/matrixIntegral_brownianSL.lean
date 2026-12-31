module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.matrixIntegral
import MatrixChaos.Brownian.Api.Symmetries
import MatrixChaos.Brownian.Moments.Dyadic

/-! Proof of `MatrixChaos.matrixIntegral_brownianSL`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

theorem matrixIntegral_brownianSL (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (t : ℝ≥0) :
    (∀ i j, Integrable (fun ω => brownianSL hG t ω i j) P) ∧
      matrixIntegral P (brownianSL hG t) = 1 := by
  have h := (hG.transpose hd).matrixIntegral_dyadicLimit hd 1 t
    (tendstoInL2_eulerProduct_transpose_brownianSL hG t)
  refine ⟨fun i j => h.1 j i, ?_⟩
  ext i j
  have e := congrFun (congrFun h.2.1 j) i
  rw [← Matrix.transpose_apply (1 : Matrix (Fin d) (Fin d) ℝ), Matrix.transpose_one] at e
  exact e

end MatrixChaos.Provider
