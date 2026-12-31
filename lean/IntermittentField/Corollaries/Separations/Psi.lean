module

public import AnomalousScaling.Model.Core.Rotation
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # The test function `ψ(B) = E ∏ Φ_i (√2 |B_i ξ| Z_i)`

For bounded Lipschitz `Φ_i`, `ψ` is bounded and continuous on tuples of matrices
(`06-genealogy.tex:147`, the function `g`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization

namespace IntermittentField

noncomputable section

variable {d r : ℕ}

/-- `ψ(B) = E ∏_i Φ_i(√2 |B_i ξ| Z_i)` for independent standard Gaussians `Z_i`. -/
@[expose] def crsepnPsi (Φ : Fin r → ℝ → ℝ) (ξ : Vec d) (B : Fin r → Mat d) : ℝ :=
  ∫ Z, ∏ i, Φ i (Real.sqrt 2 * Book.Ch02.vecNorm (matVecMul (B i) ξ) * Z i)
    ∂(Measure.pi fun _ : Fin r ↦ gaussianReal 0 1)

private theorem crsepn_prod_abs_le {Φ : Fin r → ℝ → ℝ} {CΦ : ℝ} (hΦb : ∀ i x, |Φ i x| ≤ CΦ)
    (z : Fin r → ℝ) : |∏ i, Φ i (z i)| ≤ |CΦ| ^ r := by
  rw [Finset.abs_prod]
  calc ∏ i, |Φ i (z i)| ≤ ∏ _i : Fin r, |CΦ| := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) ?_
        exact fun i _ ↦ (hΦb i _).trans (le_abs_self _)
    _ = |CΦ| ^ r := by simp

theorem crsepnPsi_abs_le {Φ : Fin r → ℝ → ℝ} {CΦ : ℝ} (hΦb : ∀ i x, |Φ i x| ≤ CΦ) (ξ : Vec d)
    (B : Fin r → Mat d) : |crsepnPsi Φ ξ B| ≤ |CΦ| ^ r := by
  refine (abs_integral_le_integral_abs).trans ?_
  exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    (integrable_const (|CΦ| ^ r)) (Filter.Eventually.of_forall fun Z ↦
      crsepn_prod_abs_le hΦb _)).trans (by simp)

theorem continuous_crsepnPsi {Φ : Fin r → ℝ → ℝ} {CΦ : ℝ} (hΦb : ∀ i x, |Φ i x| ≤ CΦ)
    (hΦc : ∀ i, Continuous (Φ i)) (ξ : Vec d) : Continuous (crsepnPsi Φ ξ) := by
  have hn : Continuous fun (A : Mat d) ↦ Book.Ch02.vecNorm (matVecMul A ξ) := by
    unfold Book.Ch02.vecNorm matVecMul
    fun_prop
  have h0 : Continuous fun a : Fin r → ℝ ↦ ∫ Z, ∏ i, Φ i (Real.sqrt 2 * a i * Z i)
      ∂(Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) := by
    refine continuous_of_dominated (bound := fun _ ↦ |CΦ| ^ r) (fun a ↦ ?_) (fun a ↦ ?_)
      (integrable_const _) (Filter.Eventually.of_forall fun Z ↦ ?_)
    · exact (continuous_finsetProd _ fun i _ ↦ (hΦc i).comp
        (continuous_const.mul (continuous_apply i))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun Z ↦ by
        rw [Real.norm_eq_abs]
        exact crsepn_prod_abs_le hΦb fun i ↦ Real.sqrt 2 * a i * Z i
    · exact continuous_finsetProd _ fun i _ ↦ (hΦc i).comp
        ((continuous_const.mul (continuous_apply i)).mul continuous_const)
  exact h0.comp (continuous_pi fun i ↦ hn.comp (continuous_apply i))

end

end IntermittentField
