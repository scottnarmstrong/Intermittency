module

public import AZCondensed.Frozen.Defs.blockLength
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Scale comparisons for the real moment error terms. -/

public section

open Filter
open scoped Topology

namespace AZCondensed.Fresh.Multiplier

theorem blockLength_mul_rpow_tendsto_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun γ : ℝ ↦ (blockLength γ : ℝ) * γ ^ r) (𝓝[>] 0) (𝓝 0) := by
  have hlog3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  have hlog := tendsto_log_mul_rpow_nhdsGT_zero hr
  have hroot : Tendsto (fun γ : ℝ ↦ γ ^ r) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuous_rpow_const hr.le).continuousAt (x := (0 : ℝ))
    change Tendsto (fun x : ℝ ↦ x ^ r) (𝓝 0) (𝓝 ((0 : ℝ) ^ r)) at hc
    rw [Real.zero_rpow hr.ne'] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have htop : Tendsto (fun γ : ℝ ↦ -(3 / 4 / Real.log 3) * (Real.log γ * γ ^ r) + γ ^ r)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, zero_add] using (tendsto_const_nhds.mul hlog).add hroot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with γ hγ
    exact mul_nonneg (Int.cast_nonneg (Int.ceil_nonneg (by positivity))) (Real.rpow_nonneg hγ.1.le _)
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with γ hγ
    have hb : (blockLength γ : ℝ) ≤ (3 / 4 : ℝ) * |Real.logb 3 γ| + 1 :=
      (Int.ceil_lt_add_one _).le
    rw [Real.logb, abs_div, abs_of_pos hlog3,
      abs_of_nonpos (Real.log_nonpos hγ.1.le hγ.2)] at hb
    calc
      _ ≤ ((3 / 4 : ℝ) * (-Real.log γ / Real.log 3) + 1) * γ ^ r :=
        mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hγ.1.le _)
      _ = _ := by ring

/-- Proposition 4.5 (small parameters). For fixed dimensional block multiplier J, the cubic and
quartic errors are bounded uniformly by a multiple of the first-order error. -/
theorem exists_fresh_small_parameter_bound (J : ℕ) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (g : ℕ) (p : ℝ), 1 ≤ g → (g : ℝ) ≤ 3 * J * (blockLength γ : ℝ) →
        2 ≤ p → p ^ 2 * γ * g ≤ 1 →
        γ * (g : ℝ) ^ 3 ≤ C * γ * (blockLength γ : ℝ) ^ 3 ∧
        C * γ * (blockLength γ : ℝ) ^ 3 ≤ 1 ∧
        p ^ 2 * (γ * g) ^ (3 / 2 : ℝ) + p ^ 4 * γ ^ 2 * g ≤ C * p ^ 2 * γ := by
  let B : ℝ := max (3 * J) 2
  have hB : 0 < B := by exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hC : 0 < B ^ 3 := by positivity
  have ht : Tendsto (fun γ : ℝ ↦ B * ((blockLength γ : ℝ) * γ ^ (1 / 3 : ℝ)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (blockLength_mul_rpow_tendsto_zero (r := 1 / 3) (by norm_num))
  obtain ⟨δ, hδ, hsmall⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).mem_iff.1
    (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  refine ⟨B ^ 3, min δ (1 / 4), hC, lt_min hδ (by norm_num), min_le_right _ _, ?_⟩
  intro γ hγ hγmax g p _hg hgmax _hp hpg
  have hh : 0 ≤ (blockLength γ : ℝ) := Int.cast_nonneg (Int.ceil_nonneg (by positivity))
  have hroot : (γ ^ (1 / 3 : ℝ)) ^ 3 = γ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hγ.le]
    norm_num
  have hsmall' : B * ((blockLength γ : ℝ) * γ ^ (1 / 3 : ℝ)) ≤ 1 :=
    (hsmall (show γ ∈ Set.Ioc 0 δ from ⟨hγ, hγmax.trans (min_le_left _ _)⟩)).le
  have hb : B ^ 3 * γ * (blockLength γ : ℝ) ^ 3 ≤ 1 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ B * ((blockLength γ : ℝ) * γ ^ (1 / 3 : ℝ))) hsmall' 3
    rw [mul_pow, mul_pow, hroot, one_pow] at h
    linarith only [show B ^ 3 * γ * (blockLength γ : ℝ) ^ 3 =
      B ^ 3 * ((blockLength γ : ℝ) ^ 3 * γ) by ring, h]
  have hg' : γ * (g : ℝ) ^ 3 ≤ B ^ 3 * γ * (blockLength γ : ℝ) ^ 3 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg g)
      (hgmax.trans (mul_le_mul_of_nonneg_right (show (3 * J : ℝ) ≤ B from le_max_left _ _) hh)) 3
    rw [mul_pow] at h
    calc
      _ ≤ γ * (B ^ 3 * (blockLength γ : ℝ) ^ 3) := mul_le_mul_of_nonneg_left h hγ.le
      _ = _ := by ring
  have hr : (γ * (g : ℝ)) ^ (3 / 2 : ℝ) ≤ γ := by
    have he : ((γ * (g : ℝ)) ^ (3 / 2 : ℝ)) ^ 2 = γ ^ 2 * (γ * (g : ℝ) ^ 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
      rw [mul_pow]
      ring
    apply le_of_sq_le_sq _ hγ.le
    rw [he]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hg'.trans hb) (sq_nonneg γ)
  refine ⟨hg', hb, ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left hr (sq_nonneg p)
  have h₂ : p ^ 4 * γ ^ 2 * g ≤ p ^ 2 * γ := by
    have h := mul_le_mul_of_nonneg_left hpg (show 0 ≤ p ^ 2 * γ by positivity)
    linarith only [h, show p ^ 4 * γ ^ 2 * g = (p ^ 2 * γ) * (p ^ 2 * γ * g) by ring]
  have hB2 : 2 ≤ B := le_max_right _ _
  have hC2 : 2 ≤ B ^ 3 := by
    calc
      2 ≤ (2 : ℝ) ^ 3 := by norm_num
      _ ≤ B ^ 3 := pow_le_pow_left₀ (by norm_num) hB2 3
  have hfinal := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 (sq_nonneg p)) hγ.le
  linarith only [h₁, h₂, hfinal]

end AZCondensed.Fresh.Multiplier
