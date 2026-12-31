module

public import AZCondensed.Frozen.Defs.observationVector
public import AZCondensed.Frozen.Defs.latticeAverage
public import AZCondensed.Frozen.Defs.structureFunction
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import AZCondensed.Model.Obs.Identity
import AZCondensed.Model.Meas.Observation
import AZCondensed.Prelim.Misc.HaarMoment
import AZCondensed.Prelim.Haar.SphereLaw
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! The cell structure function expressed through the unrotated observation vector. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AZCondensed.Model

/-- Equation (3.27) (rotation stationarity). After pullback and translation, the normalized rotated
cell moment is the Haar average of the projection of the unrotated observation vector. -/
theorem cell_observation_moment_rotation {d : ℕ} (M : ABKModel d)
    (n m : ℤ) (z e e' : Vec d) (p : ℝ) (hI : IsRotationInvariant M)
    (hm : n + 2 ≤ m)
    (hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
    (he : vecNorm e = 1) (he' : e' ≠ 0) (hp : 1 ≤ p) :
    ENNReal.ofReal (vecNorm e' ^ p) * structureFunction M n e e' p m =
      ENNReal.ofReal (kappa d p)⁻¹ * ∫⁻ ω, ENNReal.ofReal (latticeAverage z n (m - 2) (fun y ↦
        ∫ R : Matrix.orthogonalGroup (Fin d) ℝ,
          |vecDot (observationVector M n e' none z m y ω) (matVecMul (matTranspose R.1) e)| ^ p ∂haarO d))
        ∂M.P.toMeasure := by
  refine cell_observation_moment_rotation_of_inputs M ?_ n m z e e' p hI hm hz he he' hp
  intro n' m' z' y f ξ hnm hz' hy hyz obs hf ω
  apply observationVector_dot M n' m' hnm z' y f hz' hy hyz obs _ ω ξ
  intro hSome
  rw [← vecNorm_sq_eq_vecNormSq, hf hSome, one_pow]

/-- Equation (3.27). The expected cell average of the observation-vector norm to power `p` equals
the structure function times the observation-direction norm to power `p`. -/
theorem cell_observation_moment_eq {d : ℕ} (M : ABKModel d)
    (n m : ℤ) (z e e' : Vec d) (p : ℝ) (hI : IsRotationInvariant M)
    (hm : n + 2 ≤ m)
    (hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
    (he : vecNorm e = 1) (he' : e' ≠ 0) (hp : 1 ≤ p) :
    (∫⁻ ω, ENNReal.ofReal (latticeAverage z n (m - 2)
      (fun y ↦ vecNorm (observationVector M n e' none z m y ω) ^ p)) ∂M.P.toMeasure) =
      ENNReal.ofReal (vecNorm e' ^ p) * structureFunction M n e e' p m := by
  have hd := M.shellPrefix.dimension
  have hk := (kappa_pos_le_one hd hp).1
  have hproj (v : Vec d) :
      (∫ R : Matrix.orthogonalGroup (Fin d) ℝ,
        |vecDot v (matVecMul (matTranspose R.1) e)| ^ p ∂haarO d) = kappa d p * vecNorm v ^ p := by
    have hdot (R : Matrix.orthogonalGroup (Fin d) ℝ) :
        vecDot v (matVecMul (matTranspose R.1) e) = vecDot (matVecMul R.1 v) e := by
      change dotProduct v (R.1.transpose.mulVec e) = dotProduct (R.1.mulVec v) e
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp_rw [hdot]
    rw [(Misc.integral_haarO_projected_moment hd hp e v).2.1, he, Real.one_rpow, mul_one]
  rw [cell_observation_moment_rotation M n m z e e' p hI hm hz he he' hp]
  simp_rw [hproj]
  have hmean (ω : ℤ → ShellField d) :
      latticeAverage z n (m - 2) (fun y ↦ kappa d p * vecNorm (observationVector M n e' none z m y ω) ^ p) =
        kappa d p * latticeAverage z n (m - 2) (fun y ↦ vecNorm (observationVector M n e' none z m y ω) ^ p) := by
    unfold latticeAverage
    simp_rw [mul_comm (kappa d p)]
    rw [← finsum_mem_mul]
    ring
  simp_rw [hmean, ENNReal.ofReal_mul hk.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hk.le),
    inv_mul_cancel₀ hk.ne', ENNReal.ofReal_one, one_mul]

end AZCondensed.Model
