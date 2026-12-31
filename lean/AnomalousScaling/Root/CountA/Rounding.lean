module

public import AnomalousScaling.Prelim.Defs.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rounding at the bottom of the band

The nested lattices in `sections/07-root.tex:413–415` have odd ratios,
so rounding once at the bottom of the band preserves all path centres
in the band. The half-open rounding cells include the lower endpoint.
-/

public section

open Homogenization

namespace AnomalousScaling.Root

private theorem countA_floor_round_odd (x : ℝ) (n : ℕ) :
    ⌊(⌊x + 1 / 2⌋ : ℝ) / (3 : ℝ) ^ n + 1 / 2⌋ =
      ⌊x / (3 : ℝ) ^ n + 1 / 2⌋ := by
  let N := (3 : ℤ) ^ n
  let a := ⌊x / (3 : ℝ) ^ n + 1 / 2⌋
  have hn : 0 < (3 : ℝ) ^ n := pow_pos three_pos _
  obtain ⟨k, hk⟩ : Odd N := Odd.pow (by decide)
  have he : (3 : ℝ) ^ n / 2 = (k : ℝ) + 1 / 2 := by
    have hc : ((N : ℤ) : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
    simp only [N, Int.cast_pow, Int.cast_ofNat] at hc
    linarith only [hc]
  have hhalf : (1 / 2 : ℝ) * 3 ^ n = 3 ^ n / 2 := by ring
  have hlo : (a : ℝ) * (3 : ℝ) ^ n - k ≤ x + 1 / 2 := by
    have h := (le_div_iff₀ hn).1 (show (a : ℝ) - 1 / 2 ≤ x / (3 : ℝ) ^ n by
      linarith only [Int.floor_le (x / (3 : ℝ) ^ n + 1 / 2)])
    rw [sub_mul, hhalf] at h
    linarith only [h, he]
  have hhi : x + 1 / 2 < (a + 1 : ℤ) * (3 : ℝ) ^ n - k := by
    have h := (div_lt_iff₀ hn).1 (show x / (3 : ℝ) ^ n < (a : ℝ) + 1 - 1 / 2 by
      linarith only [Int.lt_floor_add_one (x / (3 : ℝ) ^ n + 1 / 2)])
    push_cast
    rw [sub_mul, hhalf] at h
    linarith only [h, he]
  have hlo' : a * N - k ≤ ⌊x + 1 / 2⌋ :=
    Int.le_floor.2 (by simpa only [Int.cast_sub, Int.cast_mul, N, Int.cast_pow, Int.cast_ofNat] using hlo)
  have hhi' : ⌊x + 1 / 2⌋ < (a + 1) * N - k :=
    Int.floor_lt.2 (by simpa only [Int.cast_sub, Int.cast_mul, N, Int.cast_pow, Int.cast_ofNat] using hhi)
  have hloR : (a : ℝ) * (3 : ℝ) ^ n - k ≤ (⌊x + 1 / 2⌋ : ℝ) := by
    exact_mod_cast hlo'
  apply Int.floor_eq_iff.2
  constructor
  · have h : ((a : ℝ) - 1 / 2) * (3 : ℝ) ^ n ≤ (⌊x + 1 / 2⌋ : ℝ) := by
      rw [sub_mul, hhalf]
      linarith only [hloR, he]
    linarith only [(le_div_iff₀ hn).2 h]
  · have h : (⌊x + 1 / 2⌋ : ℝ) < ((a : ℝ) + 1 - 1 / 2) * (3 : ℝ) ^ n := by
      rw [sub_mul, hhalf]
      have hnext : (a + 1) * N - k - 1 ≥ ⌊x + 1 / 2⌋ := by omega
      have hnextR : ((a : ℝ) + 1) * (3 : ℝ) ^ n - k - 1 ≥ (⌊x + 1 / 2⌋ : ℝ) := by
        exact_mod_cast hnext
      linarith only [hnextR, he]
    linarith only [(div_lt_iff₀ hn).2 h]

/-- Rounding `z` to the lattice for scale `l + 2` preserves every path centre for
scales at least `l + 2`, when `l` is marked. -/
theorem pathCentre_eq_round_of_marked {d : ℕ} (T : Finset ℤ) {l i : ℤ}
    (hl : l ∈ T) (hi : l + 2 ≤ i) (z : Vec d) :
    pathCentre T i ((3 : ℝ) ^ (l + 1) • fun j ↦
      (⌊z j / (3 : ℝ) ^ (l + 1) + 1 / 2⌋ : ℝ)) = pathCentre T i z := by
  let S := T.filter (fun t ↦ t + 2 ≤ i)
  have hm : l ∈ S := Finset.mem_filter.2 ⟨hl, hi⟩
  have hs : S.Nonempty := ⟨l, hm⟩
  let k := S.max' hs
  have hk : l ≤ k := Finset.le_max' _ _ hm
  obtain ⟨n, hn⟩ : ∃ n : ℕ, k + 1 = l + 1 + n := ⟨(k - l).toNat, by omega⟩
  have hr : (3 : ℝ) ^ (k + 1) = (3 : ℝ) ^ (l + 1) * (3 : ℝ) ^ n := by
    rw [hn, zpow_add₀ three_ne_zero, zpow_natCast]
  ext j
  unfold pathCentre
  rw [dite_eq_left hs, dite_eq_left hs]
  simp only [Pi.smul_apply, smul_eq_mul]
  change (3 : ℝ) ^ (k + 1) * (⌊((3 : ℝ) ^ (l + 1) * _) / (3 : ℝ) ^ (k + 1) + 1 / 2⌋ : ℝ) =
    (3 : ℝ) ^ (k + 1) * (⌊z j / (3 : ℝ) ^ (k + 1) + 1 / 2⌋ : ℝ)
  rw [hr, mul_div_mul_left _ _ (zpow_ne_zero _ three_ne_zero), ← div_div]
  rw [countA_floor_round_odd]

end AnomalousScaling.Root
