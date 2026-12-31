module

public import AnomalousScaling.LocalStability.Defs.Region
import AnomalousScaling.LocalStability.Far.Scale
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-!
# Normalizing the far chain

The lower cube's energy normalization converts each inverse volume in the chain
into the square root of the corresponding volume ratio (AZ `12:384–388`).
-/

public section

open MeasureTheory Homogenization
open AnomalousScaling.LocalStability.Whitney
open scoped ENNReal

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

private theorem far_normalized_volume_ratio (z : Vec d) (σ : ℤ → ℝ) (a l : ℤ)
    (ha : 0 < σ a) (hl : 0 < σ l) (hcomp : σ a ≤ 2 * σ l) :
    Real.sqrt (σ a * (volume (cube z a)).toReal) *
        (Real.sqrt (σ l * (volume (cube z l)).toReal))⁻¹ ≤
      2 * (3 : ℝ) ^ (-(d : ℝ) * ((l : ℝ) - a) / 2) := by
  let v := fun j ↦ (volume (cube z j)).toReal
  have hv (j : ℤ) : v j = ((3 : ℝ) ^ j) ^ d := (compare_cube_domain z j).2.2.2
  have hv₀ (j : ℤ) : 0 < v j := by rw [hv]; positivity
  change Real.sqrt (σ a * v a) * (Real.sqrt (σ l * v l))⁻¹ ≤ _
  rw [← div_eq_mul_inv, ← Real.sqrt_div (mul_pos ha (hv₀ a)).le, mul_div_mul_comm,
    Real.sqrt_mul (div_nonneg ha.le hl.le)]
  have he : Real.sqrt (v a / v l) = (3 : ℝ) ^ (-(d : ℝ) * ((l : ℝ) - a) / 2) := by
    rw [hv a, hv l, ← div_pow, ← zpow_sub₀ three_ne_zero, Real.sqrt_eq_rpow,
      ← Real.rpow_intCast, ← Real.rpow_mul_natCast zero_le_three, ← Real.rpow_mul zero_le_three]
    congr 1
    push_cast
    ring
  rw [he]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg zero_le_three _)
  exact (Real.sqrt_le_iff.2 ⟨by norm_num, (div_le_iff₀ hl).2 (by linarith only [hcomp, hl])⟩)

/-- The normalized boundary term and each drift term acquire the volume ratios in
AZ `12:386`. Their sum gives the decay in `e.loc.farbound`. -/
theorem loc_far_normalized_chain_le (d : ℕ) (hd : 2 ≤ d) (z : Vec d) (σ : ℤ → ℝ)
    (hσ : ∀ l, 0 < σ l) {L' L : ℤ} (hspan : farOffset d + 3 ≤ L - L') {γ F : ℝ}
    (hγ : 0 ≤ γ) (hF : 0 ≤ F)
    (hcomp : ∀ l, farScale d L' ≤ l → σ (farScale d L') ≤ 2 * σ l) :
    let a := farScale d L'
    let b := L - 1
    let N := fun l ↦ Real.sqrt (σ l * (volume (cube z l)).toReal)
    let t : ℝ := (L : ℝ) - L'
    N a * ((N b)⁻¹ + Real.sqrt γ * F * ∑ l ∈ Finset.Icc a b,
        (3 : ℝ) ^ (-(1 - γ) * ((L : ℝ) - l)) * (N l)⁻¹) ≤
      (2 * (3 : ℝ) ^ ((d : ℝ) * ((farOffset d : ℝ) + 1) / 2)) *
        ((3 : ℝ) ^ (-(d : ℝ) * t / 2) +
          Real.sqrt γ * (1 + t) * (3 : ℝ) ^ (-(1 - γ) * t) * F) := by
  intro a b N t
  let v (k : ℤ) : ℝ := (3 : ℝ) ^ (-(d : ℝ) * ((k : ℝ) - a) / 2)
  let r (k : ℤ) : ℝ := (3 : ℝ) ^ (-(1 - γ) * ((L : ℝ) - k))
  have hab : a ≤ b := by dsimp [a, b, farScale]; omega
  have hrat (k : ℤ) (hk : a ≤ k) : N a * (N k)⁻¹ ≤ 2 * v k :=
    far_normalized_volume_ratio z σ a k (hσ _) (hσ _) (hcomp k hk)
  have hsum : N a * (∑ k ∈ Finset.Icc a b, r k * (N k)⁻¹) ≤
      2 * ∑ k ∈ Finset.Icc a b, r k * v k := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [mul_left_comm (N a), mul_left_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hrat k (Finset.mem_Icc.1 hk).1) (Real.rpow_nonneg zero_le_three _)
  calc
    _ = N a * (N b)⁻¹ + Real.sqrt γ * F * (N a * ∑ l ∈ Finset.Icc a b, r l * (N l)⁻¹) := by ring
    _ ≤ 2 * (v b + Real.sqrt γ * F * ∑ l ∈ Finset.Icc a b, r l * v l) := by
      have hh := add_le_add (hrat b hab) (mul_le_mul_of_nonneg_left hsum (mul_nonneg (Real.sqrt_nonneg γ) hF))
      convert hh using 1
      ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (loc_far_scale_sum_le d hd hγ hF hspan) zero_le_two
      convert hh using 1
      · dsimp [v, b]
        push_cast
        ring
      · dsimp [t]
        ring

end AnomalousScaling.LocalStability
