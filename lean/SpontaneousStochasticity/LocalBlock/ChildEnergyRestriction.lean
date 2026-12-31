module

public import SpontaneousStochasticity.Interfaces.Energy
public import Algsuperdiff.Section4.Support.NormalizedL2
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The energy cost of restricting to a fine window -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open scoped ENNReal

/-- Restricting energy from a translated child Dirichlet cube to an
included fine window costs exactly the square root of the volume ratio. -/
theorem localBlock_childEnergyRestriction {d : ℕ} (m k : ℤ) (z y : Vec d) (ν σ : ℝ) :
    let Q := openCube z ((3 : ℝ) ^ (m + k + 2))
    let U := openCube y ((3 : ℝ) ^ (m + 2))
    U ⊆ Q → ∀ w : H1Function Q,
    Interfaces.Common.blockNormalizedEnergy ν σ U w.grad ≤
      (3 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ)) * Interfaces.Common.blockNormalizedEnergy ν σ Q w.grad := by
  intro Q U hU w
  let f := fun x => ‖HilbertVec.ofVec (w.grad x)‖
  have hint : IntegrableOn (fun x => f x ^ 2) Q := by
    exact ((HilbertVec.ofVecL d).comp_memLp' w.grad_memVectorL2).integrable_norm_pow (by norm_num)
  have hvol (z : Vec d) (j : ℤ) :
      (volume (openCube z ((3 : ℝ) ^ j))).toReal = ((3 : ℝ) ^ j) ^ d := by
    rw [Classical.volume_openCube_side _ (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hq : 0 < (volume Q).toReal := by dsimp only [Q]; rw [hvol]; positivity
  have hu : 0 < (volume U).toReal := by dsimp only [U]; rw [hvol]; positivity
  have hratio : Real.sqrt ((volume Q).toReal / (volume U).toReal) =
      (3 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ)) := by
    dsimp only [Q, U]
    rw [hvol, hvol, ← div_pow, ← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0),
      show m + k + 2 - (m + 2) = k by omega,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_intCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  have h := normalizedL2On_le_of_subset hU hq hu hint
  rw [hratio] at h
  change Real.sqrt (ν / σ) * normalizedL2On U f ≤
    _ * (Real.sqrt (ν / σ) * normalizedL2On Q f)
  rw [mul_left_comm ((3 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ)))]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

end SpontaneousStochasticity.LocalBlock
