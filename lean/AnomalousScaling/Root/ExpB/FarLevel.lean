module

public import AnomalousScaling.Root.ExpB.FarCost
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Root.ExpB.FarMaximum

/-! # The norm of the degree-zero contribution at each level -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Root

/-- The far contribution to (07:346), with a single scale envelope in both
ranges of the far-maximum estimate. -/
theorem root_farLevel_sqrt_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ γ₀ ∈ Set.Ioc 0 (1 / 8) ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        γ ≤ γ₀ → ∀ (l m L l₁ l₃ : ℤ) (H : ℕ), l ≤ m → m ≤ l + 1 → l + 1 ≤ L →
          l₃ ≤ l₁ + H → ∀ (q : ℝ), 1 ≤ q →
            (if l₁ - H ≤ l then q + 2 * d * H else q + 16 * d) ≤ (C * γ)⁻¹ →
              ∀ (V : Window d) (S : Finset (Vec d)) (C_Q : ℝ), 1 ≤ C_Q →
                (∀ x ∈ S, ¬ V.IsNear (rotCube (V.rot : Mat d) x m)) →
                (S.card : ℝ) ≤ (3 : ℝ) ^ d * C_Q * (3 : ℝ) ^ ((d : ℝ) * max 0 ((l₃ : ℝ) - l)) →
                eLpNorm (fun ω ↦ (⨆ x : S, rootInverseEllipticity M (V.rot : Mat d) x l m L ω) ^
                  (1 / 2 : ℝ)) (ENNReal.ofReal q) (completedLaw M) ≤
                  ENNReal.ofReal ((3 : ℝ) ^ d * C_Q * C * 3 *
                    (3 : ℝ) ^ (max 0 ((l₁ : ℝ) - l) / 8)) := by
  obtain ⟨C, γ₀, hC, hγ₀, hFar⟩ := root_inverseEllipticity_far_max_moment d cstar hcstar
  refine ⟨C, γ₀, hC, hγ₀, ?_⟩
  intro γ M hM hrot hγ l m L l₁ l₃ H hlm hml hL hspan q hq horder V S C_Q hCQ hfar hcard
  let G := (3 : ℝ) ^ (max 0 ((l₁ : ℝ) - l) / 8)
  let A := (3 : ℝ) ^ d * C_Q * C * 3
  have hG : 1 ≤ G := Real.one_le_rpow (by norm_num) (by positivity)
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hCQ) hC) (by norm_num)
  have hm := measurable_root_farMaximum M V l m L S hfar
  have hmax := hFar γ M hM hrot hγ l m L l₁ l₃ H hlm hml hL hspan q hq horder
    (V.rot : Mat d) V.rot.2 S Subtype.val C_Q hCQ (by rwa [Fintype.card_coe])
  have hgrowth : (if l₁ - H ≤ l then (3 : ℝ) else (3 : ℝ) ^ (((l₁ : ℝ) - l) / 8)) ≤ 3 * G := by
    split
    · exact le_mul_of_one_le_right (by norm_num) hG
    · exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num))).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hmax' : eLpNorm (fun ω ↦ ⨆ x : S, rootInverseEllipticity M (V.rot : Mat d) x l m L ω)
      (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (A * G) := by
    refine hmax.trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp only [A]
    rw [mul_assoc (_ * C_Q * C)]
    exact mul_le_mul_of_nonneg_left hgrowth (by positivity)
  have hOne : 1 ≤ ENNReal.ofReal (A * G) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le hA hG)
  refine (root_eLpNorm_farSqrt_le M V hm q).trans
    ((ENNReal.rpow_le_rpow hmax' (by norm_num)).trans ?_)
  nth_rw 2 [← ENNReal.rpow_one (ENNReal.ofReal (A * G))]
  exact ENNReal.rpow_le_rpow_of_exponent_le hOne (by norm_num)

end AnomalousScaling.Root
