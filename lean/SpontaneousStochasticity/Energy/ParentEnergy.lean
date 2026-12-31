module

public import SpontaneousStochasticity.Energy.CubeComparison
public import SpontaneousStochasticity.Interfaces.Energy
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The common normalized energy on the four good cubes -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization MeasureTheory Algsuperdiff.Section4.Support Interfaces.Energy
open scoped ENNReal

/-- All four good cubes have normalized energies controlled by that of
their common outer cube, using the common spatial gradient. -/
theorem block_parent_energy {d : ℕ} (m k : ℤ) (hm : m ≤ k) (hk : k ≤ m + 3)
    (ν σ : ℝ)
    (w : H1Function (openCube (0 : Vec d) ((3 : ℝ) ^ k)))
    (wstar : H1Function (openCube (0 : Vec d) ((3 : ℝ) ^ (m + 3))))
    (he : w.grad = wstar.grad) :
    blockNormalizedEnergy ν σ (openCube (0 : Vec d) ((3 : ℝ) ^ k)) w.grad ≤
      (3 : ℝ) ^ (3 * (d : ℝ) / 2) *
        blockNormalizedEnergy ν σ (openCube (0 : Vec d) ((3 : ℝ) ^ (m + 3))) wstar.grad := by
  have hg := (HilbertVec.ofVecL d).toContinuousLinearMap.comp_memLp' wstar.grad_memVectorL2
  have hi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  rw [he]
  have hb := block_energy_le_of_scale_le (0 : Vec d) ν σ wstar.grad
    (r := (k : ℝ)) (s := ((m + 3 : ℤ) : ℝ)) (by exact_mod_cast hk)
  simp only [Real.rpow_intCast] at hb
  refine (hb hi).trans ?_
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _))
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hk' : ((m + 3 : ℤ) : ℝ) - (k : ℝ) ≤ 3 := by
    have hm' : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm
    push_cast
    linarith only [hm']
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg _)) (by norm_num)

end SpontaneousStochasticity.Energy
