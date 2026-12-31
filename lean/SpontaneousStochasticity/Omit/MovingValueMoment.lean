module

public import SpontaneousStochasticity.Omit.TiledPotentialError
import SpontaneousStochasticity.Omit.TileMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # The value error of the moving approximation in annealed norm -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open scoped ENNReal

/-- Uniform moments on the padded tiles give a common majorant of
the interpolation error on the full cube, with the factor `3^(a-b)`.
The number of tiles disappears by the probability average of squares. -/
theorem omission_moving_value_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} (a b : ℤ) (hab : a < b) (D : TriadicCube d → Ω → ℝ) {p B : ℝ} (hp : 2 ≤ p) (hB : 0 ≤ B) :
    let Q := originCube d b
    let T := descendantsAtDepth Q (b - a).toNat
    let W := openCube (0 : Vec d) ((3 : ℝ) ^ b)
    let U := openCube (0 : Vec d) ((3 : ℝ) ^ (b + 1))
    let Z (R : TriadicCube d) := openCube (cubeCenter R) (3 * (3 : ℝ) ^ a)
    (∀ R ∈ T, AEStronglyMeasurable (D R) μ) →
    (∀ R ∈ T, eLpNorm (D R) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B) →
    ∃ V : Ω → ℝ, MemLp V (ENNReal.ofReal p) μ ∧
      eLpNorm V (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (Real.sqrt (4 * (3 : ℝ) ^ d) * (3 : ℝ) ^ (a - b) * B) ∧
      ∀ ω (u : H1Function U) (v : H1Function W),
        (∀ x ∈ W, v.toFun x = volumeAverage (openCube x ((3 : ℝ) ^ a)) u.toFun) →
        (∀ R ∈ T, (3 : ℝ) ^ (-a) *
          normalizedL2On (Z R) (fun x => u.toFun x - volumeAverage (Z R) u.toFun) ≤ D R ω) →
        (3 : ℝ) ^ (-b) * normalizedL2On W (fun x => u.toFun x - v.toFun x) ≤ V ω := by
  intro Q T W U Z hDm hDn
  have hc : (T.card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr (descendantsAtDepth_nonempty Q (b - a).toNat)
  let w : TriadicCube d → ℝ := fun _ => (T.card : ℝ)⁻¹
  have hw : 0 ≤ (T.card : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hw₁ : ∑ i ∈ T, w i = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc]
  obtain ⟨hM, hMn⟩ := omission_finite_square_mean_moment T w (fun _ _ => hw) hw₁ D hp hB hDm hDn
  let c := Real.sqrt (4 * (3 : ℝ) ^ d) * (3 : ℝ) ^ (a - b)
  have hc' : 0 ≤ c := by dsimp [c]; positivity
  let M := fun ω => Real.sqrt (∑ i ∈ T, w i * (D i ω) ^ 2)
  change MemLp M (ENNReal.ofReal p) μ at hM
  refine ⟨c • M, hM.const_smul c, ?_, ?_⟩
  · change eLpNorm (c • M) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (c * B)
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hc', ENNReal.ofReal_mul hc']
    exact mul_le_mul' le_rfl hMn
  intro ω u v hv hD
  have h := omission_tiled_potential_error a b hab u v hv
  refine h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hc')
  change (T.card : ℝ)⁻¹ * (∑ R ∈ T,
      ((3 : ℝ) ^ (-a) * normalizedL2On (Z R) (fun x => u.toFun x - volumeAverage (Z R) u.toFun)) ^ 2)
    ≤ ∑ R ∈ T, w R * D R ω ^ 2
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun R hR => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (zpow_nonneg (by norm_num) _) (normalizedL2On_nonneg _ _)) (hD R hR) 2) hw

end SpontaneousStochasticity.Omit
