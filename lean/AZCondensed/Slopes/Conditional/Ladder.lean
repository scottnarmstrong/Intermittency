module

public import AZCondensed.Frozen.Defs.threeScaleLadder
import AZCondensed.Slopes.Matrix.Scales
import Mathlib.Tactic.LinearCombination

/-! # The scale gaps on the list used in Section 7 -/

public section

namespace AZCondensed.Slopes

private theorem threeScaleLadder_eq_ofFn (n g₀ h : ℤ) (J k : ℕ)
    (hh : 0 < h) (hJ : 64 ≤ J) (hk : 3 * J ≤ k)
    (hg₀ : n + 2 ≤ g₀) (hg₁ : g₀ ≤ n + h + 1) :
    threeScaleLadder n g₀ h J k = List.ofFn (slopeScale n g₀ h J k) := by
  let m := ladderScale g₀ h k
  let q := (k - 1) / J
  let r := (k - 1) % J
  let F (i : ℕ) := m - h - ((i : ℤ) + 1) * (J : ℤ) * h
  have hJ' : 0 < J := by omega
  have hJz : 0 < (J : ℤ) := by exact_mod_cast hJ'
  have hk' : 1 ≤ k := by omega
  have hq : 2 ≤ q := (Nat.le_div_iff_mul_le hJ').2 (by omega)
  have hqk : q - 1 ≤ k := by
    have := Nat.div_le_self (k - 1) J
    dsimp [q]
    omega
  have hr : r < J := Nat.mod_lt _ hJ'
  have hdiv : (k : ℤ) - 1 = (J : ℤ) * (q : ℤ) + (r : ℤ) := by
    have H := Nat.mod_add_div (k - 1) J
    change r + J * q = k - 1 at H
    have H' : (r : ℤ) + (J : ℤ) * (q : ℤ) = ((k - 1 : ℕ) : ℤ) := by
      exact_mod_cast H
    rw [Nat.cast_sub hk', Nat.cast_one] at H'
    linarith only [H']
  have hcut (i : ℕ) : n + 2 + (J : ℤ) * h ≤ F i ↔ i < q - 1 := by
    have he : F i - (n + 2 + (J : ℤ) * h) =
        (g₀ - (n + 2)) + ((q : ℤ) - (i : ℤ) - 2) * (J : ℤ) * h + (r : ℤ) * h := by
      dsimp [F, m, ladderScale]
      linear_combination h * hdiv
    by_cases hi : i < q - 1
    · have hqi : 0 ≤ (q : ℤ) - (i : ℤ) - 2 := by omega
      have ha := mul_nonneg (mul_nonneg hqi hJz.le) hh.le
      have hb : 0 ≤ (r : ℤ) * h := by positivity
      exact iff_of_true (by linarith only [he, hg₀, ha, hb]) hi
    · have hqi : (q : ℤ) - (i : ℤ) - 2 ≤ -1 := by omega
      have ha := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hqi hJz.le) hh.le
      have hr' : (r : ℤ) + 1 ≤ J := by omega
      have hb := mul_le_mul_of_nonneg_right hr' hh.le
      exact iff_of_false (by linarith only [he, hg₁, ha, hb]) hi
  have hf : ((List.range k).map F).filter (fun s ↦ decide (n + 2 + (J : ℤ) * h ≤ s)) =
      (List.range (q - 1)).map F := by
    conv_lhs => rw [show k = (q - 1) + (k - (q - 1)) by omega, List.range_add]
    rw [List.map_append, List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2,
      List.append_nil]
    · intro a ha h
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hi
      have := (hcut (q - 1 + j)).1 (of_decide_eq_true h)
      omega
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      exact decide_eq_true ((hcut i).2 (List.mem_range.1 hi))
  change [m, m - h] ++ ((List.range k).map F).filter _ ++ [n + 2] =
    List.ofFn (slopeScale n g₀ h J k)
  rw [hf]
  apply List.ext_getElem
  · simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range, List.length_ofFn]
    change 2 + (q - 1) + 1 = q + 2
    omega
  · intro i hi h'i
    rw [List.getElem_ofFn]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range] at hi
    have hi' : i < q + 2 := by omega
    by_cases h0 : i = 0
    · subst i
      simp [slopeScale, m, ladderScale]
    by_cases h1 : i = 1
    · subst i
      have hlast : 1 ≠ q + 1 := by omega
      change 1 ≠ (k - 1) / J + 1 at hlast
      change m - h = if 1 = (k - 1) / J + 1 then n + 2 else _
      rw [ite_eq_right hlast]
      simp only [m, ladderScale, Nat.cast_one, sub_self, zero_mul, sub_zero]
    have h2 : 2 ≤ i := by omega
    rw [List.getElem_append]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range]
    by_cases hlast : i = q + 1
    · have ht : ¬ i < 2 + (q - 1) := by omega
      change i = (k - 1) / J + 1 at hlast
      simp only [ht, dite_false, List.getElem_singleton, slopeScale, ite_eq_right h0,
        ite_eq_left hlast]
    · have ht : i < 2 + (q - 1) := by omega
      change i ≠ (k - 1) / J + 1 at hlast
      rw [dite_eq_left ht, List.getElem_append_right (by simpa using h2), List.getElem_map,
        List.getElem_range]
      simp only [List.length_cons, List.length_nil, slopeScale, ite_eq_right h0, ite_eq_right hlast]
      change F (i - 2) = m - h - ((i : ℤ) - 1) * (J : ℤ) * h
      dsimp only [F]
      rw [Nat.cast_sub h2, Nat.cast_ofNat, show (i : ℤ) - 2 + 1 = (i : ℤ) - 1 by omega]

/-- The gap bounds of (8.1) for three consecutive entries of the scale list. -/
theorem threeScaleLadder_triple_bounds {γ : ℝ} (hγ : 0 < γ) (hγ₄ : γ ≤ 1 / 4)
    (n g₀ : ℤ) (hg₀ : n + 2 ≤ g₀) (hg₁ : g₀ ≤ n + blockLength γ + 1)
    (J k : ℕ) (hJ : 64 ≤ J) (hk : 3 * J ≤ k) (i : ℕ) {m L c : ℤ}
    (hm : (threeScaleLadder n g₀ (blockLength γ) J k)[i]? = some m)
    (hL : (threeScaleLadder n g₀ (blockLength γ) J k)[i + 1]? = some L)
    (hc : (threeScaleLadder n g₀ (blockLength γ) J k)[i + 2]? = some c) :
    n + 2 ≤ c ∧ blockLength γ ≤ m - L ∧ (J : ℤ) * blockLength γ ≤ L - c ∧
      m - c ≤ 3 * (J : ℤ) * blockLength γ := by
  have hh : 0 < blockLength γ := by
    unfold blockLength
    exact Int.ceil_pos.2 (mul_pos (by norm_num)
      (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith)).ne))
  have hc' : c ∈ (threeScaleLadder n g₀ (blockLength γ) J k).drop 2 := by
    apply List.mem_of_getElem?
    rwa [List.getElem?_drop, Nat.add_comm]
  have hcn : n + 2 ≤ c := by
    simp only [threeScaleLadder, List.cons_append, List.nil_append, List.drop_succ_cons,
      List.drop_zero, List.mem_append, List.mem_filter, List.mem_singleton] at hc'
    rcases hc' with ⟨_, hc'⟩ | rfl
    · exact le_trans (le_add_of_nonneg_right (by positivity)) (of_decide_eq_true hc')
    · exact le_rfl
  rw [threeScaleLadder_eq_ofFn _ _ _ _ _ hh hJ hk hg₀ hg₁, List.getElem?_ofFn] at hm hL hc
  split at hc
  next hi =>
    rw [dite_eq_left (by omega)] at hm hL
    rcases Option.some.inj hm with rfl
    rcases Option.some.inj hL with rfl
    rcases Option.some.inj hc with rfl
    exact ⟨hcn, slopeScale_triple_gaps hγ hγ₄ n g₀ hg₀ hg₁ J k hJ hk i hi⟩
  next => contradiction

end AZCondensed.Slopes
