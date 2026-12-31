module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SpontaneousStochasticity.Cellpair.GeometricSum
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The two geometric exponents of the current estimate -/

public section

namespace SpontaneousStochasticity.Cellprob

open Filter
open scoped Topology

/-- The factor in the pairing at side length `r`, with energy and divergence
coefficients supplied separately. -/
@[expose] noncomputable def currentScaleFactor (energy divergence r : ℝ) : ℝ :=
  energy * r ^ (-1 / 4 : ℝ) + divergence * r ^ (1 / 2 : ℝ)

/-- The weighted sum over the strict scales below `m`. The two contributions
have exponents `3/4` and `3/2` after multiplying by the finer side length. -/
theorem cellprob_currentScale_sum (m : ℤ) {energy divergence : ℝ}
    (hdiv : 0 ≤ divergence) :
    let r := (3 : ℝ) ^ m
    let r' (n : ℕ) := (3 : ℝ) ^ (m - ((n : ℤ) + 1))
    Summable (fun n => r' n * currentScaleFactor energy divergence (r' n)) ∧
      (∑' n, r' n * currentScaleFactor energy divergence (r' n)) ≤
        r * currentScaleFactor energy divergence r / ((3 : ℝ) ^ (3 / 4 : ℝ) - 1) := by
  intro r r'
  have hshape {l : ℤ} :
      let t := (3 : ℝ) ^ l
      t * currentScaleFactor energy divergence t =
        energy * (3 : ℝ) ^ ((l : ℝ) * (3 / 4 : ℝ)) +
        divergence * (3 : ℝ) ^ ((l : ℝ) * (3 / 2 : ℝ)) := by
    intro t
    have ht : 0 < t := by dsimp [t]; positivity
    rw [currentScaleFactor, mul_add, mul_left_comm t energy, mul_left_comm t divergence]
    have h₁ : t * t ^ (-1 / 4 : ℝ) = t ^ (3 / 4 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht]
      norm_num
    have h₂ : t * t ^ (1 / 2 : ℝ) = t ^ (3 / 2 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht]
      norm_num
    rw [h₁, h₂]
    dsimp only [t]
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
  let b₁ := (3 : ℝ) ^ (3 / 4 : ℝ) - 1
  let b₂ := (3 : ℝ) ^ (3 / 2 : ℝ) - 1
  have hb₁ : 0 < b₁ := sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by norm_num))
  have hden : b₁ ≤ b₂ := by
    dsimp only [b₁, b₂]
    exact sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) _
  have h₁ := (Cellpair.hasSum_triadic_strict_scales m (by norm_num : (0 : ℝ) < 3 / 4)).mul_left energy
  have h₂ := (Cellpair.hasSum_triadic_strict_scales m (by norm_num : (0 : ℝ) < 3 / 2)).mul_left divergence
  have hsum : HasSum (fun n => r' n * currentScaleFactor energy divergence (r' n))
      (energy * ((3 : ℝ) ^ ((m : ℝ) * (3 / 4 : ℝ)) / b₁) +
        divergence * ((3 : ℝ) ^ ((m : ℝ) * (3 / 2 : ℝ)) / b₂)) := by
    convert h₁.add h₂ using 1
    funext n
    change (3 : ℝ) ^ (m - ((n : ℤ) + 1)) *
      currentScaleFactor energy divergence ((3 : ℝ) ^ (m - ((n : ℤ) + 1))) = _
    rw [hshape]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
  refine ⟨hsum.summable, ?_⟩
  rw [hsum.tsum_eq]
  change _ ≤ (3 : ℝ) ^ m * currentScaleFactor energy divergence ((3 : ℝ) ^ m) / b₁
  rw [hshape, add_div, mul_div_assoc, mul_div_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) hb₁ hden) hdiv)

/-- The geometric tail contributes at most the test-gradient term in the
local current estimate, with the dimension factor from cube Poincaré. -/
theorem cellprob_currentScale_gradient_sum (m : ℤ) (d : ℕ) [NeZero d]
    {energy divergence gradient : ℝ} (henergy : 0 ≤ energy)
    (hdiv : 0 ≤ divergence) (hgrad : 0 ≤ gradient) :
    let r := (3 : ℝ) ^ m
    let r' (n : ℕ) := (3 : ℝ) ^ (m - ((n : ℤ) + 1))
    (∑' n, r' n * currentScaleFactor energy divergence (r' n)) *
      (3 * Real.sqrt (d : ℝ) / (Real.pi * d) * gradient) ≤
        r * currentScaleFactor energy divergence r * gradient := by
  intro r r'
  let b := (3 : ℝ) ^ (3 / 4 : ℝ) - 1
  let G := r * currentScaleFactor energy divergence r
  have hG : 0 ≤ G := by dsimp [G, r, currentScaleFactor]; positivity
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd0 := zero_lt_one.trans_le hd
  have hdim : Real.sqrt (d : ℝ) ≤ d := Real.sqrt_le_self_iff.2 (Or.inr hd)
  have hconst : 3 * Real.sqrt (d : ℝ) / (Real.pi * d) ≤ 3 / Real.pi := by
    rw [div_le_div_iff₀ (mul_pos Real.pi_pos hd0) Real.pi_pos]
    calc
      _ = (3 * Real.pi) * Real.sqrt (d : ℝ) := by ring
      _ ≤ (3 * Real.pi) * d := mul_le_mul_of_nonneg_left hdim (by positivity)
      _ = _ := by ring
  have hb : 0 < b := sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by norm_num))
  have hnum := Cellpair.triadic_corrector_geometric_factor_lt_one
  have hnum' : 3 / Real.pi ≤ b := by
    change 3 / (Real.pi * b) < 1 at hnum
    rw [← div_div, div_lt_iff₀ hb, one_mul] at hnum
    exact hnum.le
  calc
    _ ≤ (G / b) * (3 * Real.sqrt (d : ℝ) / (Real.pi * d) * gradient) :=
      mul_le_mul_of_nonneg_right (cellprob_currentScale_sum m hdiv).2 (by positivity)
    _ ≤ (G / b) * (b * gradient) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hconst.trans hnum') hgrad)
        (div_nonneg hG hb.le)
    _ = _ := by
      rw [← mul_assoc, div_mul_cancel₀ _ hb.ne']

end SpontaneousStochasticity.Cellprob
