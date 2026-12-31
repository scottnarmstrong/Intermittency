module

public import AnomalousScaling.Frozen.Defs.admissibleRange
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Proof.Recurrence.Parameters

/-!
# The smallness conditions of the cell defect

AZ `sections/10-block.tex:60`: in the range, after decreasing `γ₀`, `pγ(2+g)²` is smaller than
any given constant, `3^{γ(g+2)} ≤ 2`, and the moment orders `2^{10}(p + dJ₀h)` are at most
`(Kγ)⁻¹`.
-/

public section

namespace AnomalousScaling.Block

theorem blk_exists_range_smallness_of_sqrt_bound (d : ℕ) (κ : ℝ) (hκ : 2 / 3 < κ) (J₀ : ℕ) (ε K : ℝ)
    (hε : 0 < ε) (hK : 0 < K) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
    ∀ γ p : ℝ, 0 < γ → γ ≤ γ₀ → p * Real.sqrt γ ≤ 1 →
    ∀ g : ℕ, (g : ℤ) ≤ J₀ * blockLength κ γ →
      p * γ * (2 + (g : ℝ)) ^ 2 ≤ ε ∧ (3 : ℝ) ^ (γ * ((g : ℝ) + 2)) ≤ 2 ∧
        2 ^ 10 * (p + (d : ℝ) * J₀ * blockLength κ γ) ≤ (K * γ)⁻¹ := by
  set A : ℝ := 2 + J₀ with hA
  have hA2 : 2 ≤ A := le_add_of_nonneg_right (Nat.cast_nonneg _)
  set B : ℝ := 2 ^ 10 * K * (1 + (d : ℝ) * J₀) with hB
  have hB0 : 0 < B := by positivity
  set δ : ℝ := min (min (ε / A ^ 2) (1 / (2 * A))) (1 / B) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min (div_pos hε (by positivity))
    (div_pos one_pos (by positivity))) (div_pos one_pos hB0)
  obtain ⟨γ₁, hγ₁, hγ₁256, hthr⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ 0
    (a := 1 / 2) (by norm_num) 2 (c' := δ) hδ0
  refine ⟨γ₁, hγ₁, hγ₁256, fun γ p hγ hγle hpsγ g hg ↦ ?_⟩
  let h := (blockLength κ γ).toNat
  have hh : (h : ℤ) = blockLength κ γ :=
    Int.toNat_of_nonneg (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ]) (abs_nonneg _)))
  have h4 : 4 ≤ h := AnomalousScaling.Range.four_le_block_length hγ (hγle.trans hγ₁256) hκ hh
  have h4R : (4 : ℝ) ≤ h := by exact_mod_cast h4
  have hthr' := (hthr γ hγ hγle h hh).2
  rw [← Real.sqrt_eq_rpow, Real.rpow_two] at hthr'
  have hsγ0 : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg _
  have hsγ1 : Real.sqrt γ ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact (hγle.trans hγ₁256).trans (by norm_num)
  have hγsq : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt hγ.le
  have hpγ : p * γ ≤ Real.sqrt γ := by
    have := mul_le_mul_of_nonneg_right hpsγ hsγ0
    rwa [mul_assoc, hγsq, one_mul] at this
  have hgR : (g : ℝ) ≤ J₀ * h := by
    have : (g : ℤ) ≤ (J₀ : ℤ) * (h : ℤ) := by rw [hh]; exact hg
    exact_mod_cast this
  have hgA : 2 + (g : ℝ) ≤ A * h := by
    rw [hA]
    nlinarith only [hgR, h4R]
  -- the three quantities are bounded by `√γ h²`
  have hh1 : (1 : ℝ) ≤ h := by linarith only [h4R]
  have hsγh : Real.sqrt γ ≤ Real.sqrt γ * (h : ℝ) ^ 2 :=
    le_mul_of_one_le_right hsγ0 (one_le_pow₀ hh1)
  have hγh : γ * h ≤ Real.sqrt γ * (h : ℝ) ^ 2 := by
    refine mul_le_mul ?_ (le_self_pow₀ hh1 two_ne_zero) (Nat.cast_nonneg _) hsγ0
    calc γ = Real.sqrt γ * Real.sqrt γ := hγsq.symm
      _ ≤ Real.sqrt γ := mul_le_of_le_one_right hsγ0 hsγ1
  have h1 : Real.sqrt γ * (h : ℝ) ^ 2 ≤ ε / A ^ 2 :=
    hthr'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : Real.sqrt γ * (h : ℝ) ^ 2 ≤ 1 / (2 * A) :=
    hthr'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : Real.sqrt γ * (h : ℝ) ^ 2 ≤ 1 / B := hthr'.trans (min_le_right _ _)
  refine ⟨?_, ?_, ?_⟩
  · have h0 : 0 ≤ 2 + (g : ℝ) := by positivity
    calc p * γ * (2 + (g : ℝ)) ^ 2 ≤ Real.sqrt γ * (A * h) ^ 2 :=
          mul_le_mul hpγ (pow_le_pow_left₀ h0 hgA 2) (by positivity) hsγ0
      _ = A ^ 2 * (Real.sqrt γ * (h : ℝ) ^ 2) := by ring
      _ ≤ A ^ 2 * (ε / A ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  · have hexp : γ * ((g : ℝ) + 2) ≤ 1 / 2 := by
      calc γ * ((g : ℝ) + 2) ≤ γ * (A * h) :=
            mul_le_mul_of_nonneg_left (by linarith only [hgA]) hγ.le
        _ = A * (γ * h) := by ring
        _ ≤ A * (1 / (2 * A)) := mul_le_mul_of_nonneg_left (hγh.trans h2) (by positivity)
        _ = 1 / 2 := by
          have : A ≠ 0 := by positivity
          field_simp
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans ?_
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
    norm_num
  · have hhR : (blockLength κ γ : ℝ) = (h : ℝ) := by exact_mod_cast hh.symm
    rw [hhR, ← one_div, le_div_iff₀ (mul_pos hK hγ)]
    have hdJ : 0 ≤ (d : ℝ) * J₀ := by positivity
    have hsum : p * γ + (d : ℝ) * J₀ * (γ * h) ≤
        (1 + (d : ℝ) * J₀) * (Real.sqrt γ * (h : ℝ) ^ 2) := by
      rw [add_mul, one_mul]
      exact add_le_add (hpγ.trans hsγh) (mul_le_mul_of_nonneg_left hγh hdJ)
    calc 2 ^ 10 * (p + (d : ℝ) * J₀ * h) * (K * γ)
        = 2 ^ 10 * K * (p * γ + (d : ℝ) * J₀ * (γ * h)) := by ring
      _ ≤ 2 ^ 10 * K * ((1 + (d : ℝ) * J₀) * (1 / B)) :=
          mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
            (by positivity)
      _ = B * (1 / B) := by rw [hB]; ring
      _ = 1 := mul_one_div_cancel hB0.ne'

theorem blk_exists_range_smallness (d : ℕ) (κ : ℝ) (hκ : 2 / 3 < κ) (J₀ : ℕ) (ε K : ℝ)
    (hε : 0 < ε) (hK : 0 < K) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ c : ℝ, 0 < c → c ≤ 1 →
    ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ g : ℕ, (g : ℤ) ≤ J₀ * blockLength κ γ →
      p * γ * (2 + (g : ℝ)) ^ 2 ≤ ε ∧ (3 : ℝ) ^ (γ * ((g : ℝ) + 2)) ≤ 2 ∧
        2 ^ 10 * (p + (d : ℝ) * J₀ * blockLength κ γ) ≤ (K * γ)⁻¹ := by
  obtain ⟨γ₀, hγ₀, hγ₀max, h⟩ := blk_exists_range_smallness_of_sqrt_bound d κ hκ J₀ ε K hε hK
  refine ⟨γ₀, hγ₀, hγ₀max, fun c hc hc1 γ p hr ↦ ?_⟩
  obtain ⟨_, _, _, _, hpsγ, _⟩ := Proof.recurrence_blockLength_range hκ hc hc1 hγ₀max hr
  exact h γ p hr.1 hr.2.1 hpsγ

end AnomalousScaling.Block
