module

public import AZCondensed.Frozen.Defs.blockLength
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The descending scales in the three-scale expansion -/

public section

namespace AZCondensed.Slopes

/-- Starting at `m = g₀ + kh`, the scales are `m, m-h, m-h-Jh, …, n+2`.
There are `(k-1)/J` scales between the first and the terminal scale. -/
@[expose] def slopeScale (n g₀ h : ℤ) (J k : ℕ) (i : Fin ((k - 1) / J + 2)) : ℤ :=
  let m := g₀ + (k : ℤ) * h
  if i.val = 0 then m
  else if i.val = (k - 1) / J + 1 then n + 2
  else m - h - ((i.val : ℤ) - 1) * (J : ℤ) * h

/-- Equation (8.1). Every consecutive triple of the descending scales has the three stated gaps. -/
theorem slopeScale_triple_gaps {γ : ℝ} (hγ : 0 < γ) (hγ₄ : γ ≤ 1 / 4)
    (n g₀ : ℤ) (hg₀ : n + 2 ≤ g₀) (hg₁ : g₀ ≤ n + blockLength γ + 1)
    (J k : ℕ) (hJ : 64 ≤ J) (hk : 3 * J ≤ k)
    (i : ℕ) (hi : i + 2 < (k - 1) / J + 2) :
    let h := blockLength γ
    let M := slopeScale n g₀ h J k ⟨i, by omega⟩
    let L₁ := slopeScale n g₀ h J k ⟨i + 1, by omega⟩
    let c := slopeScale n g₀ h J k ⟨i + 2, hi⟩
    h ≤ M - L₁ ∧ (J : ℤ) * h ≤ L₁ - c ∧ M - c ≤ 3 * (J : ℤ) * h := by
  have hh : 0 < blockLength γ := by
    unfold blockLength
    apply Int.ceil_pos.mpr
    have hl := Real.logb_neg (by norm_num : (1 : ℝ) < 3) hγ (by linarith : γ < 1)
    rw [abs_of_neg hl]
    linarith
  dsimp only
  set h := blockLength γ
  set q := (k - 1) / J with hq
  have hJ0 : 0 < J := by omega
  have hk0 : 1 ≤ k := by omega
  have hq2 : 2 ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le hJ0]
    omega
  have hJ1 : (1 : ℤ) ≤ J := by exact_mod_cast hJ0
  have hmul : h ≤ (J : ℤ) * h := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hJ1 hh.le
  let m := g₀ + (k : ℤ) * h
  let r := (k - 1) % J
  have hr : r < J := Nat.mod_lt _ hJ0
  have hkq : (k : ℤ) - 1 = (J : ℤ) * (q : ℤ) + (r : ℤ) := by
    have hdiv := Nat.mod_add_div (k - 1) J
    change r + J * q = k - 1 at hdiv
    have hdiv' : (r : ℤ) + (J : ℤ) * (q : ℤ) = ((k - 1 : ℕ) : ℤ) := by
      exact_mod_cast hdiv
    rw [Nat.cast_sub hk0, Nat.cast_one] at hdiv'
    linarith only [hdiv']
  have hlast : m - h - ((q : ℤ) - 1) * (J : ℤ) * h - (n + 2) =
      (J : ℤ) * h + (r : ℤ) * h + (g₀ - (n + 2)) := by
    dsimp [m]
    linear_combination h * hkq
  have hlastlo : (J : ℤ) * h ≤ m - h - ((q : ℤ) - 1) * (J : ℤ) * h - (n + 2) := by
    rw [hlast]
    have hr0 : 0 ≤ (r : ℤ) * h := mul_nonneg (by positivity) hh.le
    linarith only [hr0, hg₀]
  have hlasthi : m - h - ((q : ℤ) - 1) * (J : ℤ) * h - (n + 2) ≤ 2 * (J : ℤ) * h - 1 := by
    rw [hlast]
    have hr' : (r : ℤ) + 1 ≤ J := by exact_mod_cast hr
    have hmul' := mul_le_mul_of_nonneg_right hr' hh.le
    linarith only [hmul', hg₁]
  let S : Fin (q + 2) → ℤ := slopeScale n g₀ h J k
  have hstep (a : ℕ) (ha : a + 1 < q + 2) :
      let gap := S ⟨a, by omega⟩ - S ⟨a + 1, ha⟩
      h ≤ gap ∧ (0 < a → (J : ℤ) * h ≤ gap) ∧
        gap ≤ 2 * (J : ℤ) * h ∧ (a < q → gap ≤ (J : ℤ) * h) := by
    dsimp only
    by_cases ha0 : a = 0
    · subst a
      have hq' : 1 ≠ q + 1 := by omega
      simp only [S, slopeScale, ← hq, ite_true, Nat.zero_add,
        Nat.one_ne_zero, ite_false, hq', Nat.cast_one, sub_self, zero_mul, sub_zero]
      rw [show g₀ + (k : ℤ) * h - (g₀ + (k : ℤ) * h - h) = h by ring]
      exact ⟨le_rfl, by omega, by linarith only [hmul, hh], fun _ ↦ hmul⟩
    · have ha' : a ≠ q + 1 := by omega
      have ha1 : a + 1 ≠ 0 := by omega
      by_cases halast : a + 1 = q + 1
      · have haq : a = q := by omega
        subst a
        simp only [S, slopeScale, ← hq, ha0, ha', ha1, ite_false, ite_true]
        change h ≤ m - h - ((q : ℤ) - 1) * (J : ℤ) * h - (n + 2) ∧ _
        exact ⟨hmul.trans hlastlo, fun _ ↦ hlastlo, hlasthi.trans (by omega), by omega⟩
      · simp only [S, slopeScale, ← hq, ha0, ha', ha1, halast, ite_false, Nat.cast_add,
          Nat.cast_one]
        have he : m - h - ((a : ℤ) - 1) * (J : ℤ) * h -
            (m - h - ((a : ℤ) + 1 - 1) * (J : ℤ) * h) = (J : ℤ) * h := by ring
        change h ≤ _ ∧ _
        rw [he]
        exact ⟨hmul, fun _ ↦ le_rfl, by linarith only [hmul, hh], fun _ ↦ le_rfl⟩
  have hfirst := hstep i (by omega)
  have hsecond := hstep (i + 1) (by omega)
  dsimp only at hfirst hsecond
  change h ≤ S ⟨i, _⟩ - S ⟨i + 1, _⟩ ∧
    (J : ℤ) * h ≤ S ⟨i + 1, _⟩ - S ⟨i + 2, _⟩ ∧
    S ⟨i, _⟩ - S ⟨i + 2, _⟩ ≤ 3 * (J : ℤ) * h
  refine ⟨hfirst.1, hsecond.2.1 (by omega), ?_⟩
  linarith only [hfirst.2.2.2 (by omega), hsecond.2.2.1]

end AZCondensed.Slopes
