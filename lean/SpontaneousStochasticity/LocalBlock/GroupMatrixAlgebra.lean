module

public import SpontaneousStochasticity.LocalBlock.PhysicalMatrixAverage
public import SpontaneousStochasticity.LocalBlock.MatrixPairing
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Ambient.BlockMatrix

/-! # Exact signed normalization of the mean matrix term in a parent -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

/-- An interior parent contains an exact number of child centers, and
the sum of their child volumes is exactly (3^d) times the parent volume. -/
theorem localBlock_childVolume_ratio {d M : ℕ} (j k1 : ℤ)
    (hM : 2 * (M : ℝ) + 1 = (3 : ℝ) ^ (k1 + 1)) (a : Fin d → ℤ) :
    let V (n : ℤ) := (volume (openCube (0 : Vec d) ((3 : ℝ) ^ n))).toReal
    V j / V (j + k1) * ((localBlock_childIndices M a).card : ℝ) = (3 : ℝ) ^ d := by
  intro V
  have hv (r : ℤ) : V r = ((3 : ℝ) ^ r) ^ d := by
    dsimp only [V]
    rw [Classical.volume_openCube_side _ (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have he : V (j + k1) = V j * ((3 : ℝ) ^ k1) ^ d := by
    rw [hv, hv, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), mul_pow]
  rw [localBlock_card_childIndices]
  push_cast
  rw [hM, he, zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), mul_pow]
  have hv' : V j ≠ 0 := by rw [hv]; positivity
  field_simp

private theorem localBlock_linearMatrixPairing {d : ℕ} (p q : Vec d) :
    ∃ B : Mat d →ₗ[ℝ] ℝ, ∀ A, B A = vecDot p (matVecMul A q) := by
  refine ⟨{
    toFun := fun A => vecDot p (matVecMul A q)
    map_add' := fun A C => by
      change vecDot p (matVecMul (A + C) q) = _
      rw [add_matVecMul, vecDot_add_right]
    map_smul' := fun t A => by
      change vecDot p (matVecMul (t • A) q) = _
      rw [smul_matVecMul, vecDot_smul_right]
      rfl }, fun _ => rfl⟩

/-- The basis-potential contribution is the signed matrix pairing
multiplied by the exact ratio (3^d). -/
theorem localBlock_groupMatrix_signed {d : ℕ}
    (b : ℝ) (hb : b ≠ 0) (S : Finset (Fin d → ℤ)) (M : ShellSequence d → Mat d)
    (ω : ShellSequence d) (p q : Vec d) (V : ℝ) (hV : V * (S.card : ℝ) = (3 : ℝ) ^ d) :
    let y (a : Fin d → ℤ) : Vec d := b • fun i => (a i : ℝ)
    V * ∑ l ∈ S, vecDot p (matVecMul (M (ShellField.translateSequence (y l) ω)) q) =
      (3 : ℝ) ^ d * vecDot p (matVecMul (localBlock_physicalMatrixAverage (S.image y) M ω) q) := by
  intro y
  have hcard : (S.card : ℝ) ≠ 0 := by
    intro h₀
    rw [h₀, mul_zero] at hV
    exact (by positivity : 0 < (3 : ℝ) ^ d).ne hV
  obtain ⟨B, hB⟩ := localBlock_linearMatrixPairing p q
  rw [localBlock_physicalMatrixAverage_image b hb S M ω]
  simp only [← hB, map_smul, map_sum, smul_eq_mul]
  rw [← hV]
  field_simp
  rfl

end SpontaneousStochasticity.LocalBlock
