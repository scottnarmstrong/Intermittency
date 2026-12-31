module

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.SpecificLimits.Normed

/-! # A Gronwall lemma along grids

`h` is at most `L` on `[s, Λ]`, and at each `u ∈ [s, Λ]` and for each `ε > 0` is at most `K` times a
left Riemann sum of `h` on some grid of `[s, u]` (points `τ j ≤ s + j (u - s) / N`), plus `ε`.
Then `h ≤ 0` on `[s, Λ]`: the iteration `h ≤ L (K (u - s)) ^ k / k !` for every `k`.  No regularity
of `h` is needed.
-/

public section

open Finset Filter Topology Set
open scoped NNReal Nat

namespace MatrixChaos

private theorem gridGronwall_pow_succ_le (a ε : ℝ) (ha : 0 ≤ a) (hε : 0 ≤ ε) (k : ℕ) :
    a ^ (k + 1) + (k + 1) * a ^ k * ε ≤ (a + ε) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h0 : 0 ≤ ((k : ℝ) + 1) * a ^ k * ε ^ 2 := by positivity
    have e : (a + ε) * (a ^ (k + 1) + ((k : ℝ) + 1) * a ^ k * ε) =
        a ^ (k + 1 + 1) + (((k + 1 : ℕ) : ℝ) + 1) * a ^ (k + 1) * ε +
          ((k : ℝ) + 1) * a ^ k * ε ^ 2 := by push_cast; ring
    calc a ^ (k + 1 + 1) + (((k + 1 : ℕ) : ℝ) + 1) * a ^ (k + 1) * ε
        ≤ (a + ε) * (a ^ (k + 1) + ((k : ℝ) + 1) * a ^ k * ε) := by linarith
      _ ≤ (a + ε) * (a + ε) ^ (k + 1) := by gcongr
      _ = _ := by ring

/-- Left Riemann sums of `x ^ k / k!` along a uniform grid of mesh `ε` are at most the integral. -/
private theorem gridGronwall_sum_le {ε : ℝ} (hε : 0 ≤ ε) (N k : ℕ) :
    ∑ j ∈ range N, ε * (j * ε) ^ k / k ! ≤ (N * ε) ^ (k + 1) / (k + 1)! := by
  have hterm : ∀ j : ℕ, ε * (j * ε) ^ k / k ! ≤
      (((j + 1 : ℕ) * ε) ^ (k + 1) / (k + 1)! - (j * ε) ^ (k + 1) / (k + 1)!) := by
    intro j
    have h := gridGronwall_pow_succ_le (j * ε) ε (by positivity) hε k
    have hf : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have e : (((j + 1 : ℕ) : ℝ) * ε) = j * ε + ε := by push_cast; ring
    rw [e, ← sub_div, div_le_div_iff₀ hf (by exact_mod_cast Nat.factorial_pos (k + 1)),
      Nat.factorial_succ]
    push_cast
    nlinarith [h, hf]
  calc ∑ j ∈ range N, ε * (j * ε) ^ k / k !
      ≤ ∑ j ∈ range N, (((j + 1 : ℕ) * ε) ^ (k + 1) / (k + 1)! - (j * ε) ^ (k + 1) / (k + 1)!) :=
        sum_le_sum fun j _ => hterm j
    _ = (N * ε) ^ (k + 1) / (k + 1)! := by
        rw [sum_range_sub (fun j : ℕ => ((j : ℝ) * ε) ^ (k + 1) / (k + 1)!)]
        simp

/-- **Gronwall along grids.** -/
theorem gridGronwall {s Λ : ℝ≥0} {K L : ℝ} (hK : 0 ≤ K) (hL0 : 0 ≤ L) {h : ℝ≥0 → ℝ}
    (hL : ∀ u ∈ Icc s Λ, h u ≤ L)
    (hstep : ∀ u ∈ Icc s Λ, ∀ ε > 0, ∃ N : ℕ, 0 < N ∧ ∃ τ : ℕ → ℝ≥0,
      (∀ j < N, s ≤ τ j ∧ (τ j : ℝ) ≤ s + j * (((u : ℝ) - s) / N)) ∧
      h u ≤ K * ((((u : ℝ) - s) / N) * ∑ j ∈ range N, h (τ j)) + ε) :
    ∀ u ∈ Icc s Λ, h u ≤ 0 := by
  have key : ∀ k : ℕ, ∀ u ∈ Icc s Λ, h u ≤ L * (K * ((u : ℝ) - s)) ^ k / k ! := by
    intro k
    induction k with
    | zero => simpa using hL
    | succ k ih =>
      intro u hu
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨N, hN, τ, hτ, hh⟩ := hstep u hu ε hε
      have hNp : (0 : ℝ) < N := by exact_mod_cast hN
      set δ : ℝ := ((u : ℝ) - s) / N with hδ
      have hsu : (s : ℝ) ≤ u := NNReal.coe_le_coe.2 hu.1
      have hδ0 : 0 ≤ δ := by rw [hδ]; exact div_nonneg (sub_nonneg.2 hsu) hNp.le
      have hτ' : ∀ j ∈ range N, τ j ∈ Icc s Λ := fun j hj => by
        obtain ⟨h1, h2⟩ := hτ j (mem_range.1 hj)
        refine ⟨h1, NNReal.coe_le_coe.1 ?_ |>.trans hu.2⟩
        have : (j : ℝ) * δ ≤ (u : ℝ) - s := by
          rw [hδ, ← mul_div_assoc, div_le_iff₀ hNp, mul_comm]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_range.1 hj).le)
            (sub_nonneg.2 hsu)
        linarith
      calc h u ≤ K * (δ * ∑ j ∈ range N, h (τ j)) + ε := hh
        _ ≤ _ + ε := by
          gcongr
          calc K * (δ * ∑ j ∈ range N, h (τ j))
              = K * ∑ j ∈ range N, δ * h (τ j) := by rw [mul_sum]
            _ ≤ K * ∑ j ∈ range N, δ * (L * (K * (j * δ)) ^ k / k !) := by
                refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) hK
                refine mul_le_mul_of_nonneg_left ((ih _ (hτ' j hj)).trans ?_) hδ0
                have h1 : (0 : ℝ) ≤ τ j - s := sub_nonneg.2 (NNReal.coe_le_coe.2 (hτ j (mem_range.1 hj)).1)
                have h2 := (hτ j (mem_range.1 hj)).2
                gcongr
                linarith
            _ = L * ∑ j ∈ range N, (K * δ) * (j * (K * δ)) ^ k / k ! := by
                rw [mul_sum, mul_sum]
                exact sum_congr rfl fun j _ => by ring
            _ ≤ L * (N * (K * δ)) ^ (k + 1) / (k + 1)! := by
                rw [mul_div_assoc]
                exact mul_le_mul_of_nonneg_left (gridGronwall_sum_le (mul_nonneg hK hδ0) _ k) hL0
            _ = _ := by
                congr 3
                rw [hδ]
                field_simp
  intro u hu
  have hlim : Tendsto (fun k : ℕ => L * (K * ((Λ : ℝ) - s)) ^ k / k !) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using
      (FloorSemiring.tendsto_pow_div_factorial_atTop (K * ((Λ : ℝ) - s))).const_mul L
  refine ge_of_tendsto' hlim fun k => (key k u hu).trans ?_
  have hsu : (s : ℝ) ≤ u := NNReal.coe_le_coe.2 hu.1
  have : (u : ℝ) ≤ Λ := NNReal.coe_le_coe.2 hu.2
  have : (u : ℝ) - s ≤ (Λ : ℝ) - s := by linarith
  gcongr
