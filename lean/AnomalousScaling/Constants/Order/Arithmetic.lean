module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import AnomalousScaling.Common.Range.Arithmetic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic behind the order of the constants

Consequences of the choices of Appendix A, (Q2), for the block length
`h = ⌈κ |log₃ γ|⌉`, and the two threshold conditions of Table A.1 which are not
a single power condition: the moment orders `M (p + h)`, and the capped rare
events of Lemma `l.root.threshold`.
-/

public section

namespace AnomalousScaling.Constants

open Real

/-- Appendix A, (Q2): `3^{a h} ≤ 3^a γ^{-a}`, as `h ≤ |log₃ γ| + 1`; used with
`a = 2 s_f N_* ≤ 1/64`. -/
theorem three_rpow_mul_block_length_le {κ γ a : ℝ} {h : ℕ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hκ : κ ≤ 1) (hh : (h : ℤ) = ⌈κ * |logb 3 γ|⌉)
    (ha : 0 ≤ a) :
    (3 : ℝ) ^ (a * h) ≤ 3 ^ a * γ ^ (-a) := by
  have hle : (h : ℝ) ≤ 1 - logb 3 γ := by
    have h1 := (AnomalousScaling.Range.block_length_bounds hh).2
    have h2 := mul_le_mul_of_nonneg_right hκ (abs_nonneg (logb 3 γ))
    rw [one_mul, abs_of_nonpos (logb_nonpos (by norm_num) hγ.le hγ1)] at h2
    rw [abs_of_nonpos (logb_nonpos (by norm_num) hγ.le hγ1)] at h1
    linarith only [h1, h2]
  calc
    (3 : ℝ) ^ (a * h) ≤ 3 ^ (a + logb 3 γ * (-a)) :=
      rpow_le_rpow_of_exponent_le (by norm_num)
        ((mul_le_mul_of_nonneg_left hle ha).trans_eq (by ring))
    _ = 3 ^ a * γ ^ (-a) := by
      rw [rpow_add (by norm_num), rpow_mul (by norm_num),
        rpow_logb (by norm_num) (by norm_num) hγ]

/-- Table A.1, the orders `M (p + h)`: for small `γ` they stay below
`c₁ / (γ h²)` throughout the range. -/
theorem exists_threshold_moment_order {κ : ℝ} (hκ : 2 / 3 < κ) {M c₁ : ℝ}
    (hM : 0 ≤ M) (hc₁ : 0 < c₁) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ h : ℕ, (h : ℤ) = ⌈κ * |logb 3 γ|⌉ →
        ∀ p c : ℝ, 0 ≤ c → c ≤ 1 → p ^ 2 * γ * h ≤ c ^ 2 →
          M * γ * (h : ℝ) ^ 2 * (p + h) ≤ c₁ := by
  set e := c₁ / (2 * M + 1) with he
  have he0 : 0 < e := by positivity
  obtain ⟨γ₀, hγ₀, hγ₀256, H⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ 0 one_pos 3
    (lt_min one_pos (pow_pos he0 2))
  refine ⟨γ₀, hγ₀, hγ₀256, fun γ hγ hγγ₀ h hh p c hc hc1 hrange ↦ ?_⟩
  have h0 : 0 < h := (by decide : 0 < 4).trans_le
    (AnomalousScaling.Range.four_le_block_length hγ (hγγ₀.trans hγ₀256) hκ hh)
  have hsmall := (H γ hγ hγγ₀ h hh).2
  rw [rpow_one, rpow_ofNat, le_min_iff] at hsmall
  have hroot : √(γ * (h : ℝ) ^ 3) ≤ e := (sqrt_le_left he0.le).2 hsmall.2
  have hx : 0 ≤ γ * (h : ℝ) ^ 3 := by positivity
  have hxroot : γ * (h : ℝ) ^ 3 ≤ √(γ * (h : ℝ) ^ 3) :=
    (le_sqrt hx hx).2 (by nlinarith only [hx, hsmall.1])
  have hsplit : √γ * (h : ℝ) ^ (3 / 2 : ℝ) = √(γ * (h : ℝ) ^ 3) := by
    rw [sqrt_mul hγ.le, sqrt_eq_rpow ((h : ℝ) ^ 3), ← rpow_natCast_mul (Nat.cast_nonneg h)]
    norm_num [div_eq_mul_inv]
  have horder := (AnomalousScaling.Range.root_range_bounds hγ.le h0
    (AnomalousScaling.Range.mul_gamma_le_range hγ.le h0 hc hc1 hrange)).2
  rw [hsplit] at horder
  have h2e : γ * (h : ℝ) ^ 2 * (p + h) ≤ 2 * e := by linarith only [horder, hxroot, hroot]
  calc
    M * γ * (h : ℝ) ^ 2 * (p + h) = M * (γ * (h : ℝ) ^ 2 * (p + h)) := by ring
    _ ≤ M * (2 * e) := mul_le_mul_of_nonneg_left h2e hM
    _ ≤ (2 * M + 1) * e := by linarith only [he0]
    _ = c₁ := by rw [he]; field_simp

/-- Table A.1 with the exponent supplied by a rare-event order bound. -/
theorem exists_threshold_rare_power_of_rarePower {κ : ℝ} (hκ : 2 / 3 < κ) {K E : ℝ} (hK : 0 < K)
    {β : ℝ} {N : ℕ} (hN : E * κ / log 3 + 10 < β * N) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ h : ℕ, (h : ℤ) = ⌈κ * |logb 3 γ|⌉ →
        K ^ (N + 1) * exp E * (h : ℝ) ^ (K * N) * γ ^ (β * N - E * κ / log 3) ≤
          γ ^ 10 := by
  have hA : 0 < K ^ (N + 1) * exp E := mul_pos (pow_pos hK _) (exp_pos _)
  obtain ⟨γ₀, hγ₀, hγ₀256, H⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ 0
    (a := β * N - E * κ / log 3 - 10) (by linarith only [hN]) (K * N) (inv_pos.2 hA)
  refine ⟨γ₀, hγ₀, hγ₀256, fun γ hγ hγγ₀ h hh ↦ ?_⟩
  have hsmall := mul_le_mul_of_nonneg_left (H γ hγ hγγ₀ h hh).2 hA.le
  rw [mul_inv_cancel₀ hA.ne'] at hsmall
  have hsplit : γ ^ (β * N - E * κ / log 3) =
      γ ^ (β * N - E * κ / log 3 - 10) * γ ^ 10 := by
    rw [← rpow_add_natCast hγ.ne']; congr 1; push_cast; ring
  calc
    _ = (K ^ (N + 1) * exp E * (γ ^ (β * N - E * κ / log 3 - 10) *
          (h : ℝ) ^ (K * N))) * γ ^ 10 := by rw [hsplit]; ring
    _ ≤ 1 * γ ^ 10 := mul_le_mul_of_nonneg_right hsmall (pow_nonneg hγ.le _)
    _ = γ ^ 10 := one_mul _

/-- Table A.1, the condition of Lemma `l.root.threshold`, for any constant `K`
in the place of `C_∘`. -/
theorem exists_threshold_rare_power {κ : ℝ} (hκ : 2 / 3 < κ) {K E : ℝ} (hK : 0 < K)
    {N : ℕ} (hN : E * κ / log 3 + 10 < N / 4) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ h : ℕ, (h : ℤ) = ⌈κ * |logb 3 γ|⌉ →
        K ^ (N + 1) * exp E * (h : ℝ) ^ (K * N) * γ ^ ((N : ℝ) / 4 - E * κ / log 3) ≤
          γ ^ 10 := by
  simpa only [one_div_mul_eq_div] using
    (exists_threshold_rare_power_of_rarePower hκ hK (β := 1 / 4)
      (by simpa only [one_div_mul_eq_div] using hN))

end AnomalousScaling.Constants
