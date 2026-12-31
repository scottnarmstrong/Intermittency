module

public import MatrixChaos.Frozen.Defs.stochSum
public import MatrixChaos.Frozen.Defs.eulerProduct
public import MatrixChaos.Frozen.Defs.eulerProductRight
public import MatrixChaos.Tree.Backward.Reverse

/-! # Reversal of the Riemann sums and of the Euler products

`sections/06-pf-brownian.tex:71`. The backward sum of `N` against `B` over `[τ, Λ]` (`θ = 1`, `N` at the right
endpoints) is the forward Itô sum of `Ň := N(Λ - ·)` against `B̌ = backRev B Λ` over `[0, Λ - τ]`, and the
right Euler products of `B̌` over `[0, Λ]` are the left Euler products of `B`:
`(1 + ΔB̌_0) ⋯ (1 + ΔB̌_{n-1}) = (1 + ΔB_{n-1}) ⋯ (1 + ΔB_0)`.
-/

public section

open Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*}

/-- The reflected grid point: `τ + (M - k) (Λ - τ) / M = Λ - k (Λ - τ) / M`. -/
private theorem back_grid {τ Λ : ℝ≥0} (hτ : τ ≤ Λ) {M k : ℕ} (hM : M ≠ 0) (hk : k ≤ M) :
    τ + ((M - k : ℕ) : ℝ≥0) * (Λ - τ) / M = Λ - (k : ℝ≥0) * (Λ - τ) / M := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have hcast : (((M - k : ℕ) : ℝ≥0) : ℝ) = (M : ℝ) - k := by
    rw [NNReal.coe_natCast, Nat.cast_sub hk]
  have h1 : (k : ℝ≥0) * (Λ - τ) / M ≤ Λ := by
    rw [← NNReal.coe_le_coe]
    have : (k : ℝ) ≤ M := by exact_mod_cast hk
    have h2 : (k : ℝ) * ((Λ : ℝ) - τ) / M ≤ (Λ : ℝ) - τ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sub_nonneg.2 (show (τ : ℝ) ≤ Λ from hτ)]
    simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_sub hτ]
    linarith [τ.coe_nonneg]
  apply NNReal.eq
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_sub hτ,
    NNReal.coe_sub h1, hcast, NNReal.coe_natCast]
  field_simp
  ring

/-- **Reversal of the Riemann sums.** -/
theorem stochSum_backRev (B N : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) {τ Λ : ℝ≥0} (hτ : τ ≤ Λ)
    {M : ℕ} (hM : M ≠ 0) (ω : Ω) :
    stochSum 1 B N (fun _ _ => 1) τ Λ M ω =
      stochSum 0 (backRev B Λ) (fun s => N (Λ - s)) (fun _ _ => 1) 0 (Λ - τ) M ω := by
  simp only [stochSum, backRev, sub_self, zero_smul, zero_add, one_smul, add_zero, mul_one, sub_zero,
    tsub_zero]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  have e1 : (((M - 1 - k : ℕ) : ℝ≥0) + 1) = ((M - k : ℕ) : ℝ≥0) := by
    rw [← Nat.cast_succ]; congr 1; omega
  have e2 : (((M - 1 - k : ℕ) : ℝ≥0)) = ((M - (k + 1) : ℕ) : ℝ≥0) := by
    congr 1; omega
  have h1 := back_grid hτ hM hk'.le
  have h2 := back_grid hτ hM (Nat.succ_le_of_lt hk')
  rw [e1, h1, e2, h2]
  push_cast
  rw [← sub_sub_sub_cancel_left]

/-- **Reversal of the Euler products**: the right products of `B̌` over `[0, Λ]` are the left products of
`B`, `(1 + ΔB̌_0) ⋯ (1 + ΔB̌_{M-1}) = (1 + ΔB_{M-1}) ⋯ (1 + ΔB_0)`. -/
theorem eulerProductRight_backRev (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (Λ : ℝ≥0) {M : ℕ}
    (hM : M ≠ 0) (ω : Ω) : eulerProductRight (backRev B Λ) Λ M ω = eulerProduct B 1 Λ M ω := by
  have hlist : ∀ g : ℕ → Matrix (Fin d) (Fin d) ℝ,
      (List.range M).map (fun j => g (M - 1 - j)) = (List.range M).reverse.map g := by
    intro g
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_range]
  have := hlist fun j => 1 + (1 : ℝ) • meshIncrement B Λ M j ω
  simp only [eulerProduct, eulerProductRight]
  rw [← this]
  refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
  have hj' := List.mem_range.1 hj
  have g1 := back_grid (zero_le : (0 : ℝ≥0) ≤ Λ) hM hj'.le
  have g2 := back_grid (zero_le : (0 : ℝ≥0) ≤ Λ) hM (Nat.succ_le_of_lt hj')
  simp only [zero_add, tsub_zero, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] at g1 g2
  have e1 : (((M - 1 - j : ℕ) : ℝ≥0) + 1) = ((M - j : ℕ) : ℝ≥0) := by
    rw [← Nat.cast_succ]; congr 1; omega
  have e2 : (((M - 1 - j : ℕ) : ℝ≥0)) = ((M - (j + 1) : ℕ) : ℝ≥0) := by
    congr 1; omega
  simp only [meshIncrement, backRev, one_smul]
  rw [e1, e2, g1, g2, sub_sub_sub_cancel_left]

end MatrixChaos
