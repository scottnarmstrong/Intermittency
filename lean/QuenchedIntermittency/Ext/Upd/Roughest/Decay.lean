module

public import QuenchedIntermittency.Frozen.Defs.roughestExponent
import QuenchedIntermittency.Ext.Upd.Roughest.LogAlgebra

/-! # A strict roughness bound gives uniform cell decay -/

public section

open Filter Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace QuenchedIntermittency

/-- An exponent strictly below the liminf gives one power bound at every
depth, after enlarging its constant for the finitely many shallow depths. -/
theorem qirough_cell_decay {d : ℕ} [NeZero d] {ξ : Vec d} (hξ : vecNorm ξ = 1)
    {ω : ℤ → ShellField d} {α : ℝ} (hα : (α : EReal) < roughestExponent ξ hξ ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℤ) (hN : 2 ≤ N),
      roughestCell N hN ξ hξ ω ≤ C * (3 : ℝ) ^ (-α * (N : ℝ)) := by
  let G (k : ℕ) := roughestCell ((k : ℤ) + 2) (by omega) ξ hξ ω
  let L (k : ℕ) := (3 : ℝ) ^ (-α * ((k : ℝ) + 2))
  have hL (k : ℕ) : 0 < L k := by dsimp [L]; positivity
  have he := eventually_lt_of_lt_liminf hα
  have hG : ∀ᶠ k in atTop, G k ≤ L k := by
    filter_upwards [he] with k hk
    by_contra! h
    have hc : (0 : ℝ) < (((k : ℝ) + 2) * Real.log 3)⁻¹ := by
      exact inv_pos.2 (mul_pos (by positivity) (Real.log_pos (by norm_num)))
    have hlog := ENNReal.log_le_log (ENNReal.ofReal_le_ofReal h.le)
    have hmul := mul_le_mul_of_nonneg_right hlog (show (0 : EReal) ≤
      ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ) by exact_mod_cast hc.le)
    have hr := qirough_log_scaled_power k (-α) 1 1
    simp only [ENNReal.rpow_one, mul_one, ENNReal.log_one, EReal.coe_one, zero_mul, mul_zero, add_zero, EReal.coe_neg] at hr
    change ENNReal.log (ENNReal.ofReal (L k)) * _ ≤ ENNReal.log (ENNReal.ofReal (G k)) * _ at hmul
    rw [hr] at hmul
    exact hk.not_ge (by simpa only [neg_neg] using EReal.neg_le_neg_iff.mpr hmul)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hG
  let C := 1 + ∑ k ∈ Finset.range k₀, max 0 (G k / L k)
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
  have hAll (k : ℕ) : G k ≤ C * L k := by
    by_cases hk : k₀ ≤ k
    · exact (hk₀ k hk).trans (le_mul_of_one_le_left (hL k).le hC)
    · apply (div_le_iff₀ (hL k)).1
      exact (le_max_right _ _).trans ((Finset.single_le_sum (f := fun i ↦ max 0 (G i / L i))
        (fun _ _ ↦ le_max_left _ _) (Finset.mem_range.mpr (lt_of_not_ge hk))).trans
          (le_add_of_nonneg_left zero_le_one))
  refine ⟨C, zero_lt_one.trans_le hC, fun N hN ↦ ?_⟩
  let k := (N - 2).toNat
  have hk : (k : ℤ) + 2 = N := by dsimp [k]; omega
  have hk' : (k : ℝ) + 2 = (N : ℝ) := by exact_mod_cast hk
  simpa only [G, L, hk, hk'] using hAll k

end QuenchedIntermittency
