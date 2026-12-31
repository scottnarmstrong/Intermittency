module

public import AnomalousScaling.Frozen.Defs.haarO
public import IntermittentField.Frozen.Defs.sphereProb
public import AnomalousScaling.Model.Core.Rotation
import AnomalousScaling.Prelim.Pullback.Cells
import AnomalousScaling.Prelim.Shared.OrthogonalReflection
import AnomalousScaling.Prelim.Defs.Rotation
import IntermittentField.Exponents.Dimension.Sphere
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The Haar image of `R ↦ Rᵗe` is the uniform measure on the sphere (*Lagrangian intermittency*, Remark 2.6, 07:80–82)
-/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField IntermittentField.Dimension
open scoped ENNReal

namespace LagrangianIntermittency.Paths

variable {d : ℕ}

/-- `x ↦ Rᵗx` as a linear isometry of Euclidean space. -/
private noncomputable def lirot_transposeIsometry {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (matVecMul (matTranspose R) (WithLp.ofLp x))
  invFun x := WithLp.toLp 2 (matVecMul R (WithLp.ofLp x))
  map_add' _ _ := congrArg (WithLp.toLp 2) (Matrix.mulVec_add (matTranspose R) _ _)
  map_smul' c _ := congrArg (WithLp.toLp 2) (Matrix.mulVec_smul (matTranspose R) c _)
  left_inv _ := congrArg (WithLp.toLp 2) (matVecMul_matVecMul_transpose hR _)
  right_inv _ := congrArg (WithLp.toLp 2) (matVecMul_transpose_matVecMul hR _)
  norm_map' x := vecNorm_matVecMul_orthogonal (orthogonal_transpose_mem hR) (WithLp.ofLp x)

/-- **The Haar image of `R ↦ Rᵗe` is `σ`**, for a unit vector `e`. -/
theorem lirot_lintegral_haarO_sphere (hd : 0 < d) {e : Vec d}
    (he : Book.Ch02.vecNorm e = 1) {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ R, f (matVecMul (matTranspose R.1) e) ∂haarO d =
      ∫⁻ ξ, f (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) ∂sphereProb d := by
  have := isProbabilityMeasure_haarO (d := d)
  have : (haarO d).IsHaarMeasure := by unfold haarO; infer_instance
  have := isProbabilityMeasure_sphereProb hd
  have hF : Measurable fun z : Matrix.orthogonalGroup (Fin d) ℝ × USphere d ↦
      f (matVecMul (matTranspose z.1.1) (WithLp.ofLp z.2.1)) := by
    refine hf.comp (Continuous.measurable ?_)
    exact (continuous_subtype_val.comp continuous_fst).matrix_transpose.matrix_mulVec
      ((PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp continuous_snd))
  have hdot : ∀ v : Vec d, Book.Ch02.vecNorm v = 1 → dotProduct v v = 1 := fun v hv ↦ by
    have h : ‖WithLp.toLp 2 v‖ ^ 2 = 1 := by
      rw [show ‖WithLp.toLp 2 v‖ = 1 from hv, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq] at h
    simpa only [dotProduct, sq] using h
  -- for every point `ξ` of the sphere the Haar integral is the one at `e`
  have hconst : ∀ ξ : USphere d,
      ∫⁻ R, f (matVecMul (matTranspose R.1) (WithLp.ofLp ξ.1)) ∂haarO d =
        ∫⁻ R, f (matVecMul (matTranspose R.1) e) ∂haarO d := fun ξ ↦ by
    have hξ : Book.Ch02.vecNorm (WithLp.ofLp ξ.1) = 1 := by
      change ‖ξ.1‖ = 1
      simp
    obtain ⟨S, hS⟩ := Fresh.exists_orthogonalGroup_mulVec_eq e (WithLp.ofLp ξ.1)
      ((hdot e he).trans (hdot _ hξ).symm)
    have hmul : ∀ R : Matrix.orthogonalGroup (Fin d) ℝ,
        matVecMul (matTranspose R.1) (WithLp.ofLp ξ.1) =
          matVecMul (matTranspose (S⁻¹ * R).1) e := fun R ↦ by
      have h : matTranspose (S⁻¹ * R).1 = matTranspose R.1 * S.1 := by
        change Matrix.transpose (Matrix.transpose S.1 * R.1) = Matrix.transpose R.1 * S.1
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [h, ← hS]
      exact Matrix.mulVec_mulVec e (matTranspose R.1) S.1
    simp_rw [hmul]
    exact lintegral_mul_left_eq_self
      (fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦ f (matVecMul (matTranspose R.1) e)) S⁻¹
  -- `σ` is invariant under `ξ ↦ Rᵗξ`
  have hinv : ∀ R : Matrix.orthogonalGroup (Fin d) ℝ,
      ∫⁻ ξ, f (matVecMul (matTranspose R.1) (WithLp.ofLp ξ.1)) ∂sphereProb d =
        ∫⁻ ξ, f (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) ∂sphereProb d := fun R ↦ by
    conv_rhs => rw [← sphereProb_map (lirot_transposeIsometry R.2)]
    exact (lintegral_map
      (hf.comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val).measurable)
      (continuous_sphereMap (lirot_transposeIsometry R.2)).measurable).symm
  calc ∫⁻ R, f (matVecMul (matTranspose R.1) e) ∂haarO d
      = ∫⁻ ξ, ∫⁻ R, f (matVecMul (matTranspose R.1) (WithLp.ofLp ξ.1)) ∂haarO d
          ∂sphereProb d := by
        simp_rw [hconst]
        rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ R, ∫⁻ ξ, f (matVecMul (matTranspose R.1) (WithLp.ofLp ξ.1)) ∂sphereProb d
          ∂haarO d := (lintegral_lintegral_swap hF.aemeasurable).symm
    _ = ∫⁻ ξ, f (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) ∂sphereProb d := by
        simp_rw [hinv]
        rw [lintegral_const, measure_univ, mul_one]

end LagrangianIntermittency.Paths
