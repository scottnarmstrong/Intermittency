module

public import SpontaneousStochasticity.Gain.PotentialOperator
public import Homogenization.Ambient.CoefficientFieldHilbert
import Homogenization.Probability.RegCoeffField.Endomorphisms
import SpontaneousStochasticity.Grad.StationarySmoothing
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Signed coordinate transformations of stationary potential generators -/

public section

namespace SpontaneousStochasticity.Gain

open Homogenization MeasureTheory Algsuperdiff.Frozen.Assumptions

variable {d : ℕ}

private theorem comparison_linear_on_coords (L : Vec d →L[ℝ] ℝ) (x : Vec d) :
    L x = ∑ i, x i * L (basisVec i) := by
  have hx : ∑ i, x i • basisVec i = x := by
    ext j
    simp [basisVec, Finset.sum_apply, Pi.single_apply]
  calc
    _ = L (∑ i, x i • basisVec i) := congrArg L hx.symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]

/-- Pulling a scalar kernel back through a linear matrix map multiplies its
gradient by the transpose. -/
theorem comparison_kernelGradient_comp_mat (R : Mat d) {ψ : Vec d → ℝ}
    (hψ : Differentiable ℝ ψ) (x : Vec d) :
    Grad.shellKernelGradient (ψ ∘ matVecMul R) x =
      matToHilbertOperator d R.transpose (Grad.shellKernelGradient ψ (matVecMul R x)) := by
  let L : Vec d →L[ℝ] Vec d := ShellField.matVecContinuousLinearMap R
  apply HilbertVec.ext
  intro i
  have hd := ((hψ (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
  change fderiv ℝ (ψ ∘ L) x (basisVec i) =
    matToHilbertOperator d R.transpose (Grad.shellKernelGradient ψ (L x)) i
  rw [hd, ContinuousLinearMap.comp_apply, comparison_linear_on_coords,
    matToHilbertOperator_apply, HilbertVec.applyMat_apply]
  change ∑ j, matVecMul R (basisVec i) j * fderiv ℝ ψ (L x) (basisVec j) = _
  have he (j : Fin d) : matVecMul R (basisVec i) j = R j i := by
    simp [matVecMul, basisVec, Pi.single_apply]
  simp only [he]
  rfl

/-- An intertwining of the sample shifts acts on the potential generators
by the corresponding transpose on their vector values. -/
theorem comparison_rotate_smoothedGradient
    (R : Mat d) (hR : IsSignedPermutationMatrix R)
    (S : ShellSequence d → ShellSequence d)
    (hS : ∀ (y : Vec d) ω, S (ShellField.translateSequence y ω) =
      ShellField.translateSequence (matVecMul R y) (S ω))
    {g : ShellSequence d → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ ω, ‖g ω‖ ≤ B)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (ω : ShellSequence d) :
    matToHilbertOperator d R.transpose (Grad.shellSmoothedGradient g ψ (S ω)) =
      Grad.shellSmoothedGradient (g ∘ S) (ψ ∘ matVecMul R) ω := by
  let W := matToHilbertOperator d R.transpose
  let H := signedPermutationHomeomorph R hR
  let u := fun y => Grad.shellRealization g (S ω) y • Grad.shellKernelGradient ψ y
  have hu : Integrable u := by
    have hcont := Grad.continuous_shellKernelGradient (hψ.of_le (by simp))
    have hk := hcont.integrable_of_hasCompactSupport (μ := volume) (Grad.hasCompactSupport_shellKernelGradient hc)
    refine hk.bdd_smul B ?_ (Filter.Eventually.of_forall fun y => hB _) 
    exact ((Grad.measurable_shellRealization hg).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hmp : MeasurePreserving H.toMeasurableEquiv volume volume :=
    measurePreserving_matVecMul_signedPermutation hR
  change W (-(∫ y, u y)) = -(∫ y, Grad.shellRealization (g ∘ S) ω y •
    Grad.shellKernelGradient (ψ ∘ matVecMul R) y)
  rw [map_neg, ← W.integral_comp_comm hu, ← hmp.integral_comp']
  congr 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  change W (Grad.shellRealization g (S ω) (matVecMul R y) •
    Grad.shellKernelGradient ψ (matVecMul R y)) =
      Grad.shellRealization (g ∘ S) ω y • Grad.shellKernelGradient (ψ ∘ matVecMul R) y
  rw [map_smul, comparison_kernelGradient_comp_mat R (hψ.differentiable (by simp))]
  change g (ShellField.translateSequence (matVecMul R y) (S ω)) • _ =
    g (S (ShellField.translateSequence y ω)) • _
  rw [hS]

end SpontaneousStochasticity.Gain
