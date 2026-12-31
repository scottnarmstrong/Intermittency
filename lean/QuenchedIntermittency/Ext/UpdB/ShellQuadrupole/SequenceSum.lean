module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-! # The telescoping sum over the stacked shells

The summation over the shells in Step D3 of `sections/13-bshells.tex` (lines 216–218). The shell
`k = r - s` responds with `T(J+1-s) - T(1-s)`, where `T(n)` is the pairing of the mean field with
the kernel truncated at the length `3^{-n}`; the sum over all shells telescopes to `J` times the
full pairing `P`. -/

public section

namespace QuenchedIntermittency.ShellQuadrupole

private theorem abs_sub_le_mul {T : ℤ → ℝ} {B : ℝ} (h : ∀ n, |T (n + 1) - T n| ≤ B) (n : ℤ)
    (j : ℕ) : |T (n + j) - T n| ≤ j * B := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := h (n + j)
    have h2 := abs_sub_le (T (n + j + 1)) (T (n + j)) (T n)
    push_cast
    rw [← add_assoc]
    linarith

private theorem sum_zpow_le (a N : ℤ) : ∑ s ∈ Finset.Icc a N, (3 : ℝ) ^ (a - s) ≤ 3 / 2 := by
  rcases lt_or_ge N a with h | h
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    norm_num
  · have key : ∑ s ∈ Finset.Icc a N, (3 : ℝ) ^ (a - s) = 3 / 2 - 1 / 2 * 3 ^ (a - N) := by
      induction N, h using Int.leInduction with
      | base => norm_num
      | succ n hn ih =>
        rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp), ih,
          show a - n = (a - (n + 1)) + 1 by ring, zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
        ring
    rw [key]
    have : (0 : ℝ) < 3 ^ (a - N) := by positivity
    linarith

private theorem sum_all {T : ℤ → ℝ} {P : ℝ} {r₀ : ℕ} (hP : ∀ n : ℤ, 1 - r₀ ≤ n → T n = P) (N J : ℕ) :
    ∑ s ∈ Finset.Icc (0 : ℤ) N, (T (J + 1 - s) - T (1 - s)) =
      J * P - ∑ j ∈ Finset.range J, T (j + 1 - N) := by
  have tel (a : ℤ) (n : ℕ) : ∑ s ∈ Finset.Icc (0 : ℤ) n, (T (a + 1 - s) - T (a - s)) =
      T (a + 1) - T (a - n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp), ih,
        show a + 1 - ((n : ℤ) + 1) = a - n by ring]
      ring
  induction J with
  | zero => simp
  | succ J ih =>
    have h := tel (J + 1) N
    rw [hP (J + 1 + 1) (by omega)] at h
    rw [Finset.sum_range_succ]
    push_cast
    rw [show ((J : ℝ) + 1) * P - (∑ j ∈ Finset.range J, T (j + 1 - N) + T (J + 1 - N)) =
      (J * P - ∑ j ∈ Finset.range J, T (j + 1 - N)) + (P - T (J + 1 - N)) by ring, ← ih, ← h,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by ring

private theorem one_sub_rpow_le {γ : ℝ} (hγ : 0 ≤ γ) {s : ℤ} (hs : 0 ≤ s) :
    0 ≤ (3 : ℝ) ^ (-(γ * s)) ∧ (3 : ℝ) ^ (-(γ * s)) ≤ 1 ∧
      |(3 : ℝ) ^ (-(γ * s)) - 1| ≤ 2 * γ * s := by
  have hs' : (0 : ℝ) ≤ s := by exact_mod_cast hs
  have h0 : 0 ≤ γ * s := mul_nonneg hγ hs'
  have h1 : (3 : ℝ) ^ (-(γ * s)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  refine ⟨by positivity, h1, ?_⟩
  have hl : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have h2 := Real.add_one_le_exp (Real.log 3 * -(γ * s))
  rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)] at h2
  rw [abs_of_nonpos (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hl h0]

/-- **The sum over the stacked shells.** Let `T(n) = P` for `n ≥ 1 - r₀`, `|T(n)| ≤ B 3^{n+L}` for
`n ≤ -L` and `|T(n+1) - T(n)| ≤ B`. For every finite set `S ⊆ [0, 3L+2]` of indices containing
`[r₀ + m + J, L]`,
`|∑_{s ∈ S} 3^{-γs} (T(J+1-s) - T(1-s)) - J P| ≤ 6 B (L + (m+1) J² + γ J L (L+J))`. -/
theorem abs_sum_shells_sub_le {T : ℤ → ℝ} {P B γ : ℝ} {r₀ m J L : ℕ} (hB : 0 ≤ B) (hγ : 0 ≤ γ)
    (hJ : 1 ≤ J) (hL : r₀ + m + J ≤ L)
    (hP : ∀ n : ℤ, 1 - r₀ ≤ n → T n = P)
    (hlow : ∀ n : ℤ, n ≤ -L → |T n| ≤ B * 3 ^ (n + L))
    (hstep : ∀ n, |T (n + 1) - T n| ≤ B) {S : Finset ℤ}
    (hS : S ⊆ Finset.Icc 0 (3 * L + 2)) (hS' : Finset.Icc (r₀ + m + J : ℤ) L ⊆ S) :
    |∑ s ∈ S, (3 : ℝ) ^ (-(γ * s)) * (T (J + 1 - s) - T (1 - s)) - J * P| ≤
      6 * B * (L + (m + 1) * J ^ 2 + γ * J * L * (L + J)) := by
  classical
  let h (s : ℤ) : ℝ := T (J + 1 - s) - T (1 - s)
  let w (s : ℤ) : ℝ := (if s ∈ S then (3 : ℝ) ^ (-(γ * s)) else 0) - 1
  let U : Finset ℤ := Finset.Icc 0 (3 * L + 2)
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJL : (J : ℝ) ≤ L := by exact_mod_cast (show J ≤ L by omega)
  have hL1 : (1 : ℝ) ≤ L := hJ'.trans hJL
  have hh (s : ℤ) : |h s| ≤ J * B := by
    have := abs_sub_le_mul hstep (1 - s) J
    rwa [show 1 - s + (J : ℤ) = J + 1 - s by ring] at this
  have hall := sum_all hP (3 * L + 2) J
  push_cast at hall
  have hrest : |∑ j ∈ Finset.range J, T (j + 1 - (3 * L + 2))| ≤ J * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun j hj ↦ ?_).trans_eq
      (by rw [Finset.card_range, nsmul_eq_mul]))
    have hj' := Finset.mem_range.1 hj
    refine (hlow _ (by omega)).trans (mul_le_of_le_one_right hB ?_)
    exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hsplit : ∑ s ∈ S, (3 : ℝ) ^ (-(γ * s)) * h s = ∑ s ∈ U, h s + ∑ s ∈ U, w s * h s := by
    rw [← Finset.sum_add_distrib, ← Finset.inter_eq_right.2 hS, ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [w]
    split_ifs <;> ring
  -- the three kinds of indices
  let e₁ (s : ℤ) : ℝ := if s ∈ Finset.Icc (0 : ℤ) (L + J) then 2 * γ * (L + J) * (J * B) else 0
  let e₂ (s : ℤ) : ℝ := if s ∈ Finset.Ioo (r₀ : ℤ) (r₀ + m + J) then J * B else 0
  let e₃ (s : ℤ) : ℝ := if s ∈ Finset.Ioc (L : ℤ) (L + J) then J * B else 0
  let e₄ (s : ℤ) : ℝ :=
    if s ∈ Finset.Icc (L + J + 1 : ℤ) (3 * L + 2) then 2 * B * 3 ^ ((L + J + 1 : ℤ) - s) else 0
  have p1 : 0 ≤ 2 * γ * (L + J) * (J * B) := by positivity
  have p2 : 0 ≤ (J : ℝ) * B := by positivity
  have n1 s : 0 ≤ e₁ s := by simp only [e₁]; split_ifs <;> [exact p1; exact le_rfl]
  have n2 s : 0 ≤ e₂ s := by simp only [e₂]; split_ifs <;> [exact p2; exact le_rfl]
  have n3 s : 0 ≤ e₃ s := by simp only [e₃]; split_ifs <;> [exact p2; exact le_rfl]
  have n4 s : 0 ≤ e₄ s := by simp only [e₄]; split_ifs <;> positivity
  have hterm : ∀ s ∈ U, |w s * h s| ≤ e₁ s + e₂ s + e₃ s + e₄ s := by
    intro s hs
    obtain ⟨hs0, hs1⟩ := Finset.mem_Icc.1 hs
    obtain ⟨g0, g1, g2⟩ := one_sub_rpow_le hγ hs0
    have hw : |w s| ≤ 1 := by
      simp only [w]
      split_ifs
      · rw [abs_of_nonpos (by linarith)]
        linarith
      · simp
    rw [abs_mul]
    by_cases c1 : s ≤ r₀
    · have : h s = 0 := by
        simp only [h]
        rw [hP _ (by omega), hP _ (by omega), sub_self]
      rw [this, abs_zero, mul_zero]
      linarith [n1 s, n2 s, n3 s, n4 s]
    by_cases c2 : s ≤ L + J
    · by_cases hsS : s ∈ S
      · have a1 : |w s| ≤ 2 * γ * (L + J) := by
          simp only [w, hsS, ite_true]
          refine g2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          exact_mod_cast c2
        have a2 : e₁ s = 2 * γ * (L + J) * (J * B) := by
          simp only [e₁]
          rw [ite_eq_left (Finset.mem_Icc.2 ⟨hs0, c2⟩)]
        have a3 := mul_le_mul a1 (hh s) (abs_nonneg _) (by positivity)
        linarith [n2 s, n3 s, n4 s]
      · have a3 : |w s| * |h s| ≤ J * B :=
          (mul_le_mul hw (hh s) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        by_cases c3 : s < r₀ + m + J
        · have a2 : e₂ s = J * B := by
            simp only [e₂]
            rw [ite_eq_left (Finset.mem_Ioo.2 ⟨by omega, c3⟩)]
          linarith [n1 s, n3 s, n4 s]
        · have c4 : ¬ s ≤ L := fun c ↦ hsS (hS' (Finset.mem_Icc.2 ⟨by omega, c⟩))
          have a2 : e₃ s = J * B := by
            simp only [e₃]
            rw [ite_eq_left (Finset.mem_Ioc.2 ⟨by omega, c2⟩)]
          linarith [n1 s, n2 s, n4 s]
    · have a2 : e₄ s = 2 * B * 3 ^ ((L + J + 1 : ℤ) - s) := by
        simp only [e₄]
        rw [ite_eq_left (Finset.mem_Icc.2 ⟨by omega, hs1⟩)]
      have b1 := hlow (J + 1 - s) (by omega)
      have b2 := hlow (1 - s) (by omega)
      have b3 : (3 : ℝ) ^ (1 - s + (L : ℤ)) ≤ 3 ^ ((L + J + 1 : ℤ) - s) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [show (J : ℤ) + 1 - s + L = L + J + 1 - s by ring] at b1
      have b4 := abs_sub (T (J + 1 - s)) (T (1 - s))
      have b5 : |w s| * |h s| ≤ |h s| := mul_le_of_le_one_left (abs_nonneg _) hw
      have b6 := mul_le_mul_of_nonneg_left b3 hB
      change |h s| ≤ _ at b4
      linarith [n1 s, n2 s, n3 s]
  have hc {α : ℝ} (hα : 0 ≤ α) (V : Finset ℤ) :
      ∑ s ∈ U, (if s ∈ V then α else 0) ≤ V.card * α := by
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right) hα
  have s1 : ∑ s ∈ U, e₁ s ≤ (L + J + 1) * (2 * γ * (L + J) * (J * B)) := by
    refine (hc p1 _).trans_eq ?_
    rw [Int.card_Icc, show ((L : ℤ) + J + 1 - 0).toNat = L + J + 1 by omega]
    push_cast
    ring
  have s2 : ∑ s ∈ U, e₂ s ≤ (m + J) * (J * B) := by
    refine (hc p2 _).trans (mul_le_mul_of_nonneg_right ?_ p2)
    rw [Int.card_Ioo]
    exact_mod_cast (show ((r₀ : ℤ) + m + J - r₀ - 1).toNat ≤ m + J by omega)
  have s3 : ∑ s ∈ U, e₃ s ≤ J * (J * B) := by
    refine (hc p2 _).trans_eq ?_
    rw [Int.card_Ioc, show ((L : ℤ) + J - L).toNat = J by omega]
  have s4 : ∑ s ∈ U, e₄ s ≤ 3 * B := by
    simp only [e₄]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.Icc_subset_Icc (by omega) le_rfl),
      ← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left (sum_zpow_le (L + J + 1) (3 * L + 2)) (by positivity : 0 ≤ 2 * B)
    linarith
  have hsum : |∑ s ∈ U, w s * h s| ≤
      (L + J + 1) * (2 * γ * (L + J) * (J * B)) + (m + J) * (J * B) + J * (J * B) + 3 * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    simp only [Finset.sum_add_distrib]
    linarith
  have hfin : ∑ s ∈ S, (3 : ℝ) ^ (-(γ * s)) * h s - J * P =
      ∑ s ∈ U, w s * h s - ∑ j ∈ Finset.range J, T (j + 1 - (3 * L + 2)) := by
    rw [hsplit, hall]
    ring
  change |∑ s ∈ S, (3 : ℝ) ^ (-(γ * s)) * h s - J * P| ≤ _
  rw [hfin]
  refine (abs_sub _ _).trans ((add_le_add hsum hrest).trans ?_)
  have q1 : (L + J + 1) * (2 * γ * (L + J) * (J * B)) ≤ 6 * B * (γ * J * L * (L + J)) := by
    have : (L + J + 1 : ℝ) ≤ 3 * L := by linarith
    calc _ ≤ (3 * L) * (2 * γ * (L + J) * (J * B)) := mul_le_mul_of_nonneg_right this p1
      _ = _ := by ring
  have q2 : (m + J) * (J * B) + J * (J * B) ≤ 6 * B * ((m + 1) * J ^ 2) := by
    have a : (m : ℝ) * (J * B) ≤ m * (J ^ 2 * B) := by
      have : (J : ℝ) * B ≤ J ^ 2 * B := mul_le_mul_of_nonneg_right (by nlinarith) hB
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have b : 0 ≤ (m : ℝ) * (J ^ 2 * B) := by positivity
    have c : 0 ≤ (J : ℝ) ^ 2 * B := by positivity
    nlinarith
  have q3 : 3 * B + J * B ≤ 6 * B * L := by
    nlinarith [mul_le_mul_of_nonneg_right hJL hB, mul_le_mul_of_nonneg_right hL1 hB]
  linarith

end QuenchedIntermittency.ShellQuadrupole
