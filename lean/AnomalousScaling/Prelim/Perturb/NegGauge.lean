module

public import Algsuperdiff.Frozen.Section24.UnitCubeSkewW2Infinity.GradientW1Infinity
public import Algsuperdiff.Frozen.Section24.UnitCubeSkewW2Infinity.W1Infinity
public import Algsuperdiff.Frozen.Section24.UnitCubeSkewW2Infinity.ValueL2
import Algsuperdiff.Section24.Sensitivity.Provider.Lambda.CubeRatio

/-!
# The signed perturbation in the adjoint response
-/

public section

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Frozen.Section24
open Algsuperdiff.Section24.Sensitivity.Provider.Lambda (matrixNorm_smul)
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ}

theorem perturb_hasWeakPartialDeriv_neg {U : Set (Vec d)} {i : Fin d}
    {f g : Vec d → ℝ} (h : HasWeakPartialDerivOn U i f g) :
    HasWeakPartialDerivOn U i (-f) (-g) := by
  intro φ hφ hc hs
  simp only [Pi.neg_apply, neg_mul, integral_neg, h φ hφ hc hs]

theorem perturb_matrixNorm_neg (A : Mat d) : matrixNorm (-A) = matrixNorm A := by
  rw [← neg_one_smul ℝ A, matrixNorm_smul, abs_neg, abs_one, one_mul]

theorem perturb_derivativeNorm_neg (D : Vec d →L[ℝ] Mat d) :
    matrixDerivativeNorm (-D) = matrixDerivativeNorm D := by
  unfold matrixDerivativeNorm
  simp only [neg_apply, perturb_matrixNorm_neg]

theorem perturb_secondDerivativeNorm_neg (D : Vec d →L[ℝ] (Vec d →L[ℝ] Mat d)) :
    matrixSecondDerivativeNorm (-D) = matrixSecondDerivativeNorm D := by
  unfold matrixSecondDerivativeNorm
  simp only [neg_apply, perturb_derivativeNorm_neg]

/-- The signed unit-cube perturbation has the same gauges. -/
theorem exists_perturb_unit_neg (h : UnitCubeSkewW2Infinity d) :
    ∃ h' : UnitCubeSkewW2Infinity d,
      h'.toLInfSkewMatrixFieldOn.1.1 = -h.toLInfSkewMatrixFieldOn.1.1 ∧
      h'.gradientW1Infinity = h.gradientW1Infinity ∧
      h'.w1Infinity = h.w1Infinity ∧ h'.valueL2 = h.valueL2 := by
  let h' : UnitCubeSkewW2Infinity d :=
    { toLInfSkewMatrixFieldOn :=
        ⟨⟨-h.toLInfSkewMatrixFieldOn.1.1, fun i j ↦ (h.toLInfSkewMatrixFieldOn.1.2 i j).neg⟩,
          h.toLInfSkewMatrixFieldOn.2.mono fun x hx ↦ by
            change symmPart (-h.toLInfSkewMatrixFieldOn.1.1 x) = 0
            rw [show symmPart (-h.toLInfSkewMatrixFieldOn.1.1 x) =
                -symmPart (h.toLInfSkewMatrixFieldOn.1.1 x) by
              ext i j
              simp [symmPart]
              ring, hx, neg_zero]⟩
      firstDeriv := -h.firstDeriv
      secondDeriv := -h.secondDeriv
      firstDeriv_memLp := fun k i j ↦ (h.firstDeriv_memLp k i j).neg
      secondDeriv_memLp := fun l k i j ↦ (h.secondDeriv_memLp l k i j).neg
      hasWeakPartialDeriv_value := fun k i j ↦ perturb_hasWeakPartialDeriv_neg
        (h.hasWeakPartialDeriv_value k i j)
      hasWeakPartialDeriv_firstDeriv := fun l k i j ↦ perturb_hasWeakPartialDeriv_neg
        (h.hasWeakPartialDeriv_firstDeriv l k i j) }
  refine ⟨h', rfl, ?_, ?_, ?_⟩
  · simp only [UnitCubeSkewW2Infinity.gradientW1Infinity, h', Pi.neg_apply,
      perturb_derivativeNorm_neg, perturb_secondDerivativeNorm_neg]
  · simp only [UnitCubeSkewW2Infinity.w1Infinity, h', Pi.neg_apply,
      perturb_derivativeNorm_neg, perturb_matrixNorm_neg]
  · simp only [UnitCubeSkewW2Infinity.valueL2, h', Pi.neg_apply, perturb_matrixNorm_neg]

end AnomalousScaling
