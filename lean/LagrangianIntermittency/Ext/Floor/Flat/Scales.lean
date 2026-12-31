module

public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # The separated scales for Proposition 9.1

The progression starts at depth `n + 2` and ends by `m - 1`.
At the surviving scales the disjoint contraction intervals can be composed. -/

public section

namespace LagrangianIntermittency

/-- The arithmetic progression in the proof of Proposition 9.1 has at least
`(m - n) / (2 * ksep)` terms. -/
theorem floorFlat_exists_scales (m n : ℤ) (hdepth : 6 ≤ m - n)
    (ksep : ℕ) (hksep : 4 ≤ ksep) :
    ∃ I : Finset ℤ, (∀ k ∈ I, n + 2 ≤ k ∧ k ≤ m - 1) ∧
      (∀ k ∈ I, ∀ k' ∈ I, k ≠ k' → (ksep : ℤ) ≤ |k - k'|) ∧
      ((m - n : ℤ) : ℝ) ≤ 2 * (ksep : ℝ) * I.card := by
  let step : ℤ := ksep
  have hs : 0 < step := by dsimp [step]; omega
  let q := (m - n - 3) / step
  have hq : 0 ≤ q := Int.ediv_nonneg (by omega) hs.le
  let f (i : ℕ) := n + 2 + (i : ℤ) * step
  have hf : Function.Injective f := by
    intro i j h
    change n + 2 + (i : ℤ) * step = n + 2 + (j : ℤ) * step at h
    have hm : (i : ℤ) * step = (j : ℤ) * step := by omega
    exact Int.ofNat_inj.mp (mul_right_cancel₀ hs.ne' hm)
  let I := (Finset.range (q.toNat + 1)).map ⟨f, hf⟩
  have hmem {k : ℤ} (hk : k ∈ I) : ∃ i : ℕ, (i : ℤ) ≤ q ∧ f i = k := by
    obtain ⟨i, hi, he⟩ := Finset.mem_map.1 hk
    have hi' := Finset.mem_range.1 hi
    exact ⟨i, by omega, he⟩
  refine ⟨I, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨i, hi, rfl⟩ := hmem hk
    have hprod := mul_le_mul_of_nonneg_right hi hs.le
    have hquo : q * step ≤ m - n - 3 := Int.ediv_mul_le _ hs.ne'
    change n + 2 ≤ n + 2 + (i : ℤ) * step ∧ n + 2 + (i : ℤ) * step ≤ m - 1
    have hn : 0 ≤ (i : ℤ) * step := mul_nonneg (by omega) hs.le
    omega
  · intro k hk k' hk' hne
    obtain ⟨i, _, rfl⟩ := hmem hk
    obtain ⟨j, _, rfl⟩ := hmem hk'
    have hne' : i ≠ j := fun h ↦ hne (congrArg f h)
    change step ≤ |n + 2 + (i : ℤ) * step - (n + 2 + (j : ℤ) * step)|
    rw [show n + 2 + (i : ℤ) * step - (n + 2 + (j : ℤ) * step) =
        ((i : ℤ) - j) * step by ring, abs_mul, abs_of_pos hs]
    have hab : 0 < |(i : ℤ) - j| := abs_pos.2 (by omega)
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ |(i : ℤ) - j| by omega) hs.le
  · have hcard : (I.card : ℤ) = q + 1 := by
      change ((Finset.map _ (Finset.range _)).card : ℤ) = _
      rw [Finset.card_map, Finset.card_range]
      omega
    have hdiv := Int.mul_ediv_add_emod (m - n - 3) step
    change step * q + (m - n - 3) % step = m - n - 3 at hdiv
    have hrem := Int.emod_lt_of_pos (m - n - 3) hs
    have hlt : m - n - 3 < step * (I.card : ℤ) := by
      rw [hcard, mul_add, mul_one]
      omega
    have hcount : m - n ≤ 2 * (ksep : ℤ) * (I.card : ℤ) := by
      have hh : m - n ≤ 2 * (step * (I.card : ℤ)) := by omega
      simpa only [step, mul_assoc] using hh
    exact_mod_cast hcount

/-- Compose a common contraction factor through a finite set of separated scales. -/
theorem floorFlat_iterate (I : Finset ℤ) {n b : ℤ} (hnb : n ≤ b)
    (hI : ∀ k ∈ I, n + 2 ≤ k ∧ k ≤ b)
    (hsep : ∀ k ∈ I, ∀ l ∈ I, k ≠ l → (2 : ℤ) ≤ |k - l|)
    {F : ℤ → ℝ} (hF : Monotone F) {q : ℝ} (hq : 0 ≤ q)
    (hcontract : ∀ k ∈ I, F (k - 2) ≤ q * F k) :
    F n ≤ q ^ I.card * F b := by
  classical
  revert b
  induction I using Finset.induction_on_max with
  | empty =>
      intro b hnb _
      simpa using hF hnb
  | insert k I hmax ih =>
      intro b hnb hb
      have hk := hb k (Finset.mem_insert_self _ _)
      have hI' (l : ℤ) (hl : l ∈ I) : l ∈ insert k I := Finset.mem_insert_of_mem hl
      have hlt (l : ℤ) (hl : l ∈ I) : l ≤ k - 2 := by
        have h := hmax l hl
        have hgap := hsep k (Finset.mem_insert_self _ _) l (hI' l hl) (by omega)
        rw [abs_of_nonneg (by omega)] at hgap
        omega
      have hstep := ih (fun l hl i hi hne ↦ hsep l (hI' l hl) i (hI' i hi) hne)
        (fun l hl ↦ hcontract l (hI' l hl)) (b := k - 2) (by omega)
        (fun l hl ↦ ⟨(hb l (hI' l hl)).1, hlt l hl⟩)
      rw [Finset.card_insert_of_notMem (fun h ↦ (lt_irrefl k) (hmax _ h)), pow_succ, mul_assoc]
      exact hstep.trans (mul_le_mul_of_nonneg_left
        ((hcontract k (Finset.mem_insert_self _ _)).trans (mul_le_mul_of_nonneg_left (hF hk.2) hq))
        (pow_nonneg hq _))

end LagrangianIntermittency
