module

public import IntermittentField.Exponents.Second.Step
public import IntermittentField.Exponents.Dimension.Sphere
import IntermittentField.Genealogy.Translated.Polar
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Second order, Pass 2: the sphere average of `|Bξ|^p` (08:260)

`∫|Bξ|^p dσ(ξ) ≥ d^{-p/2} |B|_F^p` for `p ≥ 2`: the second moment of the uniform measure on the sphere
(`Dimension.integral_coord_mul`) and Jensen's inequality.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 IntermittentField.Dimension
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

theorem extwo_sphere_cont (B : Mat d) :
    Continuous fun ξ : USphere d ↦ vecNorm (matVecMul B (WithLp.ofLp ξ.1)) := by
  unfold vecNorm matVecMul
  have : Continuous fun ξ : USphere d ↦ WithLp.ofLp ξ.1 := (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
  fun_prop

/-- The sphere average of the quadratic form of `A` is `tr A / d`. -/
theorem extwo_sphere_quad (hd : 0 < d) (A : Mat d) :
    ∫ ξ : USphere d, vecDot (WithLp.ofLp ξ.1) (matVecMul A (WithLp.ofLp ξ.1)) ∂sphereProb d =
      Matrix.trace A / d := by
  have hquad (ξ : USphere d) : vecDot (WithLp.ofLp ξ.1) (matVecMul A (WithLp.ofLp ξ.1)) =
      ∑ j, ∑ k, A j k * (ξ.1 j * ξ.1 k) := by
    simp only [vecDot, matVecMul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hquad]
  have := isProbabilityMeasure_sphereProb hd
  have hcoord : ∀ i : Fin d, Continuous fun ξ : USphere d ↦ ξ.1 i := fun i ↦
    (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  have hint : ∀ j k : Fin d, Integrable (fun ξ : USphere d ↦ ξ.1 j * ξ.1 k) (sphereProb d) := fun j k ↦
    ((hcoord j).mul (hcoord k)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ (hint j k).const_mul (A j k)]
  simp_rw [integral_finsetSum _ fun k _ ↦ (hint _ k).const_mul (A _ k), integral_const_mul, integral_coord_mul hd]
  simp [Matrix.trace, Matrix.diag, Finset.sum_mul, div_eq_mul_inv]

/-- The second moment `∫|Bξ|² dσ = |B|_F²/d`. -/
theorem extwo_sphere_second (hd : 0 < d) (B : Mat d) :
    ∫ ξ : USphere d, vecNorm (matVecMul B (WithLp.ofLp ξ.1)) ^ 2 ∂sphereProb d = MatrixChaos.frobNorm B ^ 2 / d := by
  simp_rw [← gncells_quad_gram B]
  rw [extwo_sphere_quad hd]
  have h2 := extwo_frob_sq B
  have h3 : ∀ k : Fin d, vecNorm (matVecMul B (Pi.single k 1)) ^ 2 = ∑ i, B i k ^ 2 := fun k ↦ by
    simp only [vecNorm, EuclideanSpace.norm_sq_eq, matVecMul, Real.norm_eq_abs, sq_abs, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [h3] at h2
  rw [h2]
  congr 1
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]

/-- `d^{-p/2} |B|_F^p ≤ ∫|Bξ|^p dσ` for `p ≥ 2`. -/
theorem extwo_frob_le_sphere (hd : 0 < d) (B : Mat d) {p : ℝ} (hp : 2 ≤ p) :
    (d : ℝ) ^ (-(p / 2)) * MatrixChaos.frobNorm B ^ p ≤
      ∫ ξ : USphere d, vecNorm (matVecMul B (WithLp.ofLp ξ.1)) ^ p ∂sphereProb d := by
  have := isProbabilityMeasure_sphereProb hd
  have hcont := extwo_sphere_cont B
  have hg : Continuous fun ξ : USphere d ↦ vecNorm (matVecMul B (WithLp.ofLp ξ.1)) ^ 2 := hcont.pow 2
  have hgi : Integrable (fun ξ : USphere d ↦ vecNorm (matVecMul B (WithLp.ofLp ξ.1)) ^ 2) (sphereProb d) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp2 : 1 ≤ p / 2 := by linarith
  have hJ := (convexOn_rpow hp2).map_integral_le (μ := sphereProb d) (f := fun ξ : USphere d ↦
    vecNorm (matVecMul B (WithLp.ofLp ξ.1)) ^ 2) (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith))
    isClosed_Ici (Filter.Eventually.of_forall fun ξ ↦ sq_nonneg _) hgi
    (((hcont.pow 2).rpow_const fun _ ↦ Or.inr (by linarith)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  rw [extwo_sphere_second hd B] at hJ
  have e1 : ∀ ξ : USphere d, (vecNorm (matVecMul B (WithLp.ofLp ξ.1)) ^ 2) ^ (p / 2) =
      vecNorm (matVecMul B (WithLp.ofLp ξ.1)) ^ p := fun ξ ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (vecNorm_nonneg _)]
    norm_num
    rw [mul_div_cancel₀ _ (two_ne_zero)]
  simp_rw [e1] at hJ
  refine le_trans (le_of_eq ?_) hJ
  have hF : 0 ≤ MatrixChaos.frobNorm B := by unfold MatrixChaos.frobNorm; exact Real.sqrt_nonneg _
  rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity), div_eq_mul_inv, mul_comm,
    ← Real.rpow_natCast, ← Real.rpow_mul hF]
  norm_num
  rw [show 2 * (p * (1 / 2)) = p by ring]
  exact (div_eq_mul_inv _ _).symm

end IntermittentField
