module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Truncation on a regular tree

A function on the leaves of the regular tree of depth `n` over a finite set `ι` of children is a
function `(Fin n → ι) → ℝ`; its mean over the leaves below a node is a uniform mean `𝔼`. Two
maximal functions are used: `nodeMax`, the maximum of the means over the nodes above a leaf, and
`childMax`, the maximum over the children of these nodes. The module proves, by induction on the
depth, three inequalities at a level `r`: the weak-type inequality for `nodeMax` with constant one,
the comparison of the level sets of `childMax` and `nodeMax`, and a bound for the second moment of
the excess `(|f| - r)₊` of a function whose oscillation in `L²` below every node is controlled by
the mean of a weight `W`. No maximal function of `W` occurs.
-/

public section

open Finset
open scoped BigOperators

namespace AnomalousScaling.RegularTree

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The restriction of a function on the leaves to the subtree below the child `i`. -/
@[expose] def below {n : ℕ} (f : (Fin (n + 1) → ι) → ℝ) (i : ι) : (Fin n → ι) → ℝ :=
  fun y ↦ f (Fin.cons i y)

omit [Nonempty ι] in
theorem expect_succ {n : ℕ} (f : (Fin (n + 1) → ι) → ℝ) : 𝔼 x, f x = 𝔼 i, 𝔼 y, below f i y := by
  rw [← Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (n + 1) ↦ ι)
    (fun z : ι × (Fin n → ι) ↦ f (Fin.cons z.1 z.2)) f fun _ ↦ rfl]
  exact Finset.expect_product univ univ _

private theorem expect_depth_zero (f : (Fin 0 → ι) → ℝ) :
    𝔼 x, f x = f default :=
  (Finset.expect_congr rfl fun x _ ↦ congrArg f (Subsingleton.elim x default)).trans
    (Fintype.expect_const _)

/-- The largest mean, in absolute value, over the nodes above a leaf. -/
@[expose] noncomputable def nodeMax : (n : ℕ) → ((Fin n → ι) → ℝ) → (Fin n → ι) → ℝ
  | 0, f, x => |f x|
  | n + 1, f, x => max |𝔼 y, f y| (nodeMax n (below f (x 0)) (Fin.tail x))

/-- The largest mean, in absolute value, over the children of the nodes above a leaf. -/
@[expose] noncomputable def childMax : (n : ℕ) → ((Fin n → ι) → ℝ) → (Fin n → ι) → ℝ
  | 0, _, _ => 0
  | n + 1, f, x =>
    max (univ.sup' univ_nonempty fun i ↦ |𝔼 y, below f i y|)
      (childMax n (below f (x 0)) (Fin.tail x))

/-- Below every node, the mean square oscillation of `f` is at most the mean of `W`. -/
@[expose] def OscillationLE : (n : ℕ) → (f W : (Fin n → ι) → ℝ) → Prop
  | 0, _, _ => True
  | n + 1, f, W => 𝔼 x, (f x - 𝔼 y, f y) ^ 2 ≤ 𝔼 x, W x ∧
      ∀ i, OscillationLE n (below f i) (below W i)

theorem abs_expect_le_nodeMax : ∀ (n : ℕ) (f : (Fin n → ι) → ℝ) (x : Fin n → ι),
    |𝔼 y, f y| ≤ nodeMax n f x
  | 0, f, x => by
    rw [nodeMax, expect_depth_zero, Subsingleton.elim x default]
  | n + 1, f, x => le_max_left _ _

omit [Fintype ι] [Nonempty ι] in
private theorem below_tail {n : ℕ} (f : (Fin (n + 1) → ι) → ℝ) (x : Fin (n + 1) → ι) :
    below f (x 0) (Fin.tail x) = f x := by
  rw [below, Fin.cons_self_tail]

omit [Nonempty ι] in
theorem abs_le_nodeMax : ∀ (n : ℕ) (f : (Fin n → ι) → ℝ) (x : Fin n → ι), |f x| ≤ nodeMax n f x
  | 0, _, _ => le_rfl
  | n + 1, f, x => by
    have h := abs_le_nodeMax n (below f (x 0)) (Fin.tail x)
    rw [below_tail] at h
    exact h.trans (le_max_right _ _)

omit [Nonempty ι] in
theorem nodeMax_nonneg (n : ℕ) (f : (Fin n → ι) → ℝ) (x : Fin n → ι) : 0 ≤ nodeMax n f x :=
  (abs_nonneg _).trans (abs_le_nodeMax n f x)

theorem childMax_nonneg : ∀ (n : ℕ) (f : (Fin n → ι) → ℝ) (x : Fin n → ι), 0 ≤ childMax n f x
  | 0, _, _ => le_rfl
  | n + 1, _, _ => (childMax_nonneg n _ _).trans (le_max_right _ _)

private theorem below_childMax {n : ℕ} (f : (Fin (n + 1) → ι) → ℝ) (i : ι) (y : Fin n → ι) :
    childMax n (below f i) y ≤ childMax (n + 1) f (Fin.cons i y) := by
  rw [childMax, Fin.cons_zero, Fin.tail_cons]
  exact le_max_right _ _

omit [Nonempty ι] in
private theorem below_nodeMax {n : ℕ} (f : (Fin (n + 1) → ι) → ℝ) (i : ι) (y : Fin n → ι) :
    nodeMax n (below f i) y ≤ nodeMax (n + 1) f (Fin.cons i y) := by
  rw [nodeMax, Fin.cons_zero, Fin.tail_cons]
  exact le_max_right _ _

/-- The weak-type inequality for `nodeMax`, with constant one. -/
theorem mul_expect_nodeMax_le : ∀ (n : ℕ) (f : (Fin n → ι) → ℝ) {r : ℝ}, 0 ≤ r →
    r * 𝔼 x, (if r < nodeMax n f x then 1 else 0) ≤ 𝔼 x, if r < nodeMax n f x then |f x| else 0
  | 0, f, r, _ => by
    rw [expect_depth_zero, expect_depth_zero, nodeMax]
    split_ifs with h
    · simpa using h.le
    · simp
  | n + 1, f, r, hr => by
    by_cases h : r < |𝔼 y, f y|
    · have hall : ∀ x, r < nodeMax (n + 1) f x := fun x ↦
        h.trans_le (abs_expect_le_nodeMax (n + 1) f x)
      simp only [hall, ↓reduceIte, Fintype.expect_const, mul_one]
      exact h.le.trans (abs_expect_le _ _)
    · have hiff : ∀ (i : ι) (y : Fin n → ι),
          (r < nodeMax (n + 1) f (Fin.cons i y)) = (r < nodeMax n (below f i) y) := by
        intro i y
        rw [nodeMax, Fin.cons_zero, Fin.tail_cons, lt_max_iff, eq_iff_iff]
        exact or_iff_right h
      rw [expect_succ, expect_succ, Finset.mul_expect]
      refine expect_le_expect fun i _ ↦ ?_
      simp only [below, hiff]
      exact mul_expect_nodeMax_le n (below f i) hr

/-- The level sets of `childMax` are at most `|ι|` times as large as those of `nodeMax`. -/
theorem expect_childMax_le : ∀ (n : ℕ) (f : (Fin n → ι) → ℝ) {r : ℝ}, 0 ≤ r →
    𝔼 x, (if r < childMax n f x then (1 : ℝ) else 0) ≤
      Fintype.card ι * 𝔼 x, if r < nodeMax n f x then (1 : ℝ) else 0
  | 0, f, r, hr => by
    simp only [childMax, hr.not_gt, ↓reduceIte, Finset.expect_const_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (expect_nonneg fun x _ ↦ by split_ifs <;> norm_num)
  | n + 1, f, r, hr => by
    have hK : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
    by_cases h : ∃ i, r < |𝔼 y, below f i y|
    · obtain ⟨i, hi⟩ := h
      have hle : 𝔼 x, (if r < childMax (n + 1) f x then (1 : ℝ) else 0) ≤ 1 := by
        refine (expect_le_expect (g := fun _ ↦ (1 : ℝ)) fun x _ ↦ ?_).trans
          (Fintype.expect_const _).le
        split_ifs <;> norm_num
      refine hle.trans ?_
      rw [expect_succ, Fintype.expect_eq_sum_div_card, mul_div_cancel₀ _ hK.ne']
      have hone : 𝔼 y, below (fun x ↦ if r < nodeMax (n + 1) f x then (1 : ℝ) else 0) i y = 1 := by
        refine (Finset.expect_congr rfl fun y _ ↦ ?_).trans (Fintype.expect_const (1 : ℝ))
        exact ite_eq_left (hi.trans_le ((abs_expect_le_nodeMax n _ y).trans (below_nodeMax f i y)))
      refine hone.symm.le.trans ?_
      exact single_le_sum (f := fun j ↦ 𝔼 y,
        below (fun x ↦ if r < nodeMax (n + 1) f x then (1 : ℝ) else 0) j y)
        (fun j _ ↦ expect_nonneg fun y _ ↦ by simp only [below]; split_ifs <;> norm_num)
        (mem_univ i)
    · push Not at h
      have hiff : ∀ (i : ι) (y : Fin n → ι),
          (r < childMax (n + 1) f (Fin.cons i y)) = (r < childMax n (below f i) y) := by
        intro i y
        rw [childMax, Fin.cons_zero, Fin.tail_cons, lt_max_iff, eq_iff_iff]
        exact or_iff_right (not_lt.2 (sup'_le _ _ fun j _ ↦ h j))
      rw [expect_succ, expect_succ, Finset.mul_expect]
      refine expect_le_expect fun i _ ↦ ?_
      simp only [below, hiff]
      refine (expect_childMax_le n (below f i) hr).trans ?_
      refine mul_le_mul_of_nonneg_left (expect_le_expect fun y _ ↦ ?_) hK.le
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (h1.trans_le (below_nodeMax f i y)) h2
      · exact zero_le_one
      · exact le_rfl

/-- The second moment of the excess of `|f|` over a level `r` above its mean is controlled by the
weight on the level set of `childMax`. -/
theorem expect_excess_sq_le : ∀ (n : ℕ) (f W : (Fin n → ι) → ℝ) {r : ℝ}, (∀ x, 0 ≤ W x) →
    OscillationLE n f W → |𝔼 y, f y| ≤ r →
    𝔼 x, (max (|f x| - r) 0) ^ 2 ≤ 𝔼 x, if r < childMax n f x then W x else 0
  | 0, f, W, r, hW, _, hr => by
    rw [expect_depth_zero] at hr ⊢
    rw [max_eq_right (sub_nonpos.2 hr)]
    refine le_of_eq_of_le (by norm_num) (expect_nonneg fun x _ ↦ ?_)
    split_ifs
    exacts [hW x, le_rfl]
  | n + 1, f, W, r, hW, hosc, hr => by
    by_cases h : ∃ i, r < |𝔼 y, below f i y|
    · obtain ⟨i, hi⟩ := h
      have hall : ∀ x, r < childMax (n + 1) f x := fun x ↦
        (hi.trans_le (le_sup' (fun j ↦ |𝔼 y, below f j y|) (mem_univ i))).trans_le
          (le_max_left _ _)
      simp only [hall, ↓reduceIte]
      refine (expect_le_expect fun x _ ↦ ?_).trans hosc.1
      rw [← sq_abs (f x - _)]
      refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (abs_nonneg _)) 2
      linarith [abs_sub_abs_le_abs_sub (f x) (𝔼 y, f y)]
    · push Not at h
      rw [expect_succ, expect_succ]
      refine expect_le_expect fun i _ ↦ ?_
      refine (expect_excess_sq_le n (below f i) (below W i) (fun y ↦ hW _) (hosc.2 i)
        (h i)).trans (expect_le_expect fun y _ ↦ ?_)
      simp only [below]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (h1.trans_le (below_childMax f i y)) h2
      · exact hW _
      · exact le_rfl

end AnomalousScaling.RegularTree
