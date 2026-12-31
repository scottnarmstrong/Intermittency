module

public import Mathlib.Analysis.Distribution.TestFunction

/-! # `testSmul`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:12`. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The product `χ Φ` of a scalar test function and a matrix test function. -/
noncomputable def testSmul
    (χ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (Φ : Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ :=
  fun i j => TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) χ.contDiff (Φ i j)

end MatrixChaos
