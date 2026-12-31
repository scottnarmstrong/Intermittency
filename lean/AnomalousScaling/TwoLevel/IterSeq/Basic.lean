module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The box iteration lemma on real sequences

The second assertion of AZ Lemma `l.two.chain`(a), a weighted variant of the iteration lemma
[ABK26, Lemma 4.13], stated for sequences indexed by scales. The excess `E l` and the slope
`ξ l` of the box of scale `l` enter only through the slope control `‖ξ (l-1) - ξ l‖ ≤ C₀ E l`,
the volume comparison `E (l-1) ≤ K E l`, and the one-step decay
`E (l-b) ≤ ϑ ^ b E l + ε l (1 + ‖ξ l‖)`.

Source: `sections/09-two-levels.tex`, lines 122-127 (statement) and 155-164 (proof). Every sum
`∑_l ε l` runs over the scales `l₀ + b ≤ l ≤ l₁` at which the decay is assumed.
-/

public section

namespace AnomalousScaling.TwoLevel

open Finset

/-- A finite sum of `ϑ ^ (m - l)` over scales `l ≤ m` is at most the full geometric series. -/
private theorem iterSeq_geom_le {ϑ : ℝ} (h0 : 0 < ϑ) (h1 : ϑ < 1) (m : ℤ) (s : Finset ℤ)
    (hs : ∀ l ∈ s, l ≤ m) : ∑ l ∈ s, ϑ ^ (m - l) ≤ (1 - ϑ)⁻¹ := by
  have hinj : Set.InjOn (fun l : ℤ => (m - l).toNat) s := by
    intro x hx y hy hxy
    have := hs x hx
    have := hs y hy
    simp only at hxy
    omega
  have heq : ∑ l ∈ s, ϑ ^ (m - l) = ∑ n ∈ s.image (fun l => (m - l).toNat), ϑ ^ n := by
    rw [sum_image hinj]
    refine sum_congr rfl fun l hl => ?_
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (hs l hl))]
  rw [heq, ← tsum_geometric_of_lt_one h0.le h1]
  exact (summable_geometric_of_lt_one h0.le h1).sum_le_tsum _ fun n _ => pow_nonneg h0.le n

/-- Adding the scale `l + b` to the scales above `l + 2 b` keeps them among those above
`l + b`. -/
private theorem iterSeq_peel {f : ℤ → ℝ} {l b top : ℤ} (hb : 1 ≤ b) (htop : l + b ≤ top)
    (hf : ∀ j ∈ Icc (l + b) top, 0 ≤ f j) :
    f (l + b) + ∑ j ∈ Icc (l + b + b) top, f j ≤ ∑ j ∈ Icc (l + b) top, f j := by
  have hsub : Icc (l + b + b) top ⊆ Ioc (l + b) top := fun j hj => by
    rw [mem_Icc] at hj
    rw [mem_Ioc]
    omega
  rw [← add_sum_Ioc_eq_sum_Icc htop]
  gcongr
  exact fun j hj _ => hf j (Ioc_subset_Icc_self hj)

/-- Downward induction along a chain of scales in steps of `b`. -/
private theorem iterSeq_down {b l₀ l₁ : ℤ} (hb : 1 ≤ b) {Q : ℤ → Prop}
    (htop : ∀ l ∈ Icc l₀ l₁, l₁ < l + b → Q l)
    (hstep : ∀ l ∈ Icc l₀ l₁, l + b ≤ l₁ → Q (l + b) → Q l) : ∀ l ∈ Icc l₀ l₁, Q l := by
  suffices h : ∀ n : ℕ, ∀ l ∈ Icc l₀ l₁, (l₁ - l).toNat = n → Q l from
    fun l hl => h _ l hl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hl hn
    rcases lt_or_ge l₁ (l + b) with h | h
    · exact htop l hl h
    · rw [mem_Icc] at hl
      exact hstep l (mem_Icc.2 hl) h
        (ih _ (by omega) (l + b) (mem_Icc.2 ⟨by omega, h⟩) rfl)

/-- **The box iteration lemma** (AZ Lemma `l.two.chain`(a), second assertion), on sequences.
The slopes take values in any seminormed group, and the constant `C'` depends only on
`b`, `ϑ`, `K` and `C₀`. -/
theorem exists_iterSeq_bound (b : ℕ) (hb : 1 ≤ b) (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (K C₀ : ℝ) :
    ∃ C' : ℝ, 1 ≤ C' ∧ ∀ {V : Type*} [SeminormedAddCommGroup V] (l₀ l₁ : ℤ), l₀ ≤ l₁ →
      ∀ (E ε : ℤ → ℝ) (ξ : ℤ → V),
      (∀ l ∈ Icc l₀ l₁, 0 ≤ E l) →
      (∀ l ∈ Icc (l₀ + b) l₁, 0 ≤ ε l) →
      (∀ l ∈ Ioc l₀ l₁, ‖ξ (l - 1) - ξ l‖ ≤ C₀ * E l) →
      (∀ l ∈ Ioc l₀ l₁, E (l - 1) ≤ K * E l) →
      (∀ l ∈ Icc (l₀ + b) l₁, E (l - b) ≤ ϑ ^ b * E l + ε l * (1 + ‖ξ l‖)) →
      let ς := ∑ l ∈ Icc (l₀ + b) l₁, ε l
      let P := C' * (1 + ‖ξ l₁‖ + E l₁) * Real.exp (C' * ς)
      (∀ l ∈ Icc l₀ l₁, 1 + ‖ξ l‖ ≤ P) ∧
      E l₀ ≤ C' * (ϑ ^ (l₁ - l₀) * E l₁ + P * ∑ l ∈ Icc (l₀ + b) l₁, ϑ ^ (l - l₀) * ε l) ∧
      ∑ l ∈ Icc l₀ l₁, E l + ‖ξ l₀ - ξ l₁‖ ≤ C' * (E l₁ + P * ς) := by
  -- `A`, `B`: comparison constants across at most `b` scales; `D` is the paper's `C''`.
  set k : ℝ := max K 1 with hk
  set c : ℝ := max C₀ 0 with hc
  have hk1 : 1 ≤ k := le_max_right _ _
  have hk0 : 0 ≤ k := zero_le_one.trans hk1
  have hc0 : 0 ≤ c := le_max_right _ _
  set A : ℝ := k ^ b with hA
  set B : ℝ := c * b * k ^ b with hB
  have hA1 : 1 ≤ A := one_le_pow₀ hk1
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hB0 : 0 ≤ B := by positivity
  have hϑb : ϑ ^ b < 1 := pow_lt_one₀ hϑ0.le hϑ1 (by omega)
  have hϑb0 : 0 < ϑ ^ b := pow_pos hϑ0 b
  set D : ℝ := B / (1 - ϑ ^ b) with hD
  have hD0 : 0 ≤ D := div_nonneg hB0 (by linarith)
  have hDeq : B + D * ϑ ^ b = D := by
    have : D * (1 - ϑ ^ b) = B := div_mul_cancel₀ _ (by linarith)
    linear_combination -this
  set C₁ : ℝ := (ϑ ^ b)⁻¹ * A with hC₁
  set C₂ : ℝ := 1 + B + D * A with hC₂
  set C₃ : ℝ := (1 + c) * C₁ * (1 - ϑ)⁻¹ with hC₃
  have hgeom0 : 1 ≤ (1 - ϑ)⁻¹ := (one_le_inv₀ (by linarith)).2 (by linarith)
  have hC₁1 : 1 ≤ C₁ :=
    one_le_mul_of_one_le_of_one_le ((one_le_inv₀ hϑb0).2 hϑb.le) hA1
  have hC₁0 : 0 ≤ C₁ := zero_le_one.trans hC₁1
  have hC₂1 : 1 ≤ C₂ := by
    have := mul_nonneg hD0 hA0
    linarith
  have hC₁3 : C₁ ≤ C₃ :=
    calc C₁ = 1 * C₁ * 1 := by ring
      _ ≤ (1 + c) * C₁ * (1 - ϑ)⁻¹ := by gcongr; linarith
  have hC₃0 : 0 ≤ C₃ := hC₁0.trans hC₁3
  refine ⟨C₂ + D + C₃, by linarith, ?_⟩
  intro V _ l₀ l₁ hl E ε ξ hE hε hslope hvol hdec ς P
  set C' : ℝ := C₂ + D + C₃ with hC'
  have hC'0 : 0 ≤ C' := by linarith
  have hE1 : 0 ≤ E l₁ := hE _ (right_mem_Icc.2 hl)
  have hς0 : 0 ≤ ς := sum_nonneg hε
  have hslope' : ∀ l ∈ Ioc l₀ l₁, ‖ξ (l - 1) - ξ l‖ ≤ c * E l := fun l h =>
    (hslope l h).trans <| mul_le_mul_of_nonneg_right (le_max_left _ _)
      (hE l (Ioc_subset_Icc_self h))
  have hvol' : ∀ l ∈ Ioc l₀ l₁, E (l - 1) ≤ k * E l := fun l h =>
    (hvol l h).trans <| mul_le_mul_of_nonneg_right (le_max_left _ _)
      (hE l (Ioc_subset_Icc_self h))
  -- volume comparison across at most `b` scales
  have hcomp : ∀ l ≤ l₁, ∀ t : ℕ, t ≤ b → l₀ ≤ l - t → l₀ ≤ l →
      E (l - t) ≤ A * E l ∧ ‖ξ (l - t) - ξ l‖ ≤ B * E l := by
    intro l hl1 t htb ht hl0
    have hEl : 0 ≤ E l := hE l (mem_Icc.2 ⟨hl0, hl1⟩)
    have key : ∀ s : ℕ, l₀ ≤ l - s →
        E (l - s) ≤ k ^ s * E l ∧ ‖ξ (l - s) - ξ l‖ ≤ c * s * k ^ s * E l := by
      intro s
      induction s with
      | zero => simp
      | succ s ih =>
        intro hs
        push_cast at hs ⊢
        obtain ⟨ihE, ihξ⟩ := ih (by omega)
        have hmem : l - s ∈ Ioc l₀ l₁ := mem_Ioc.2 ⟨by omega, by omega⟩
        have hstep : l - ((s : ℤ) + 1) = l - s - 1 := by ring
        have hpow : k ^ s ≤ k ^ (s + 1) := pow_le_pow_right₀ hk1 s.le_succ
        rw [hstep]
        constructor
        · calc E (l - s - 1) ≤ k * E (l - s) := hvol' _ hmem
            _ ≤ k * (k ^ s * E l) := mul_le_mul_of_nonneg_left ihE hk0
            _ = k ^ (s + 1) * E l := by ring
        · calc ‖ξ (l - s - 1) - ξ l‖
              ≤ ‖ξ (l - s - 1) - ξ (l - s)‖ + ‖ξ (l - s) - ξ l‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ c * (k ^ s * E l) + c * s * k ^ s * E l :=
                add_le_add ((hslope' _ hmem).trans (mul_le_mul_of_nonneg_left ihE hc0)) ihξ
            _ = c * (s + 1) * k ^ s * E l := by ring
            _ ≤ c * (s + 1) * k ^ (s + 1) * E l := by gcongr
    obtain ⟨h1, h2⟩ := key t ht
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk1 htb) hEl
    · rw [hB]
      gcongr
  have htop : ∀ l ∈ Icc l₀ l₁, l₁ < l + b →
      E l ≤ A * E l₁ ∧ ‖ξ l - ξ l₁‖ ≤ B * E l₁ := by
    intro l hmem h
    rw [mem_Icc] at hmem
    have hcast : l₁ - ((l₁ - l).toNat : ℤ) = l := by omega
    have := hcomp l₁ le_rfl (l₁ - l).toNat (by omega) (by omega) hl
    rwa [hcast] at this
  -- first conclusion: iterate `a + D E` downwards in steps of `b`
  set M : ℝ := C₂ * (1 + ‖ξ l₁‖ + E l₁) with hM
  have hM0 : 0 ≤ M := by positivity
  have hΦ : ∀ l ∈ Icc l₀ l₁,
      1 + ‖ξ l‖ + D * E l ≤ M * Real.exp (D * ∑ j ∈ Icc (l + b) l₁, ε j) := by
    refine iterSeq_down (b := b) (by omega) (fun l hmem h => ?_) (fun l hl0 hlb ih => ?_)
    · obtain ⟨h1, h2⟩ := htop l hmem h
      have hlmem := mem_Icc.1 hmem
      rw [Icc_eq_empty (by omega), sum_empty, mul_zero, Real.exp_zero, mul_one]
      have hξ := norm_le_norm_add_norm_sub' (ξ l) (ξ l₁)
      have hDE := mul_le_mul_of_nonneg_left h1 hD0
      have h3 : 1 + ‖ξ l‖ + D * E l ≤ 1 + ‖ξ l₁‖ + (B + D * A) * E l₁ := by linarith
      have h4 : 0 ≤ (B + D * A) * (1 + ‖ξ l₁‖) := by positivity
      refine h3.trans ?_
      rw [hM, hC₂]
      linear_combination h4 + hE1
    · rw [mem_Icc] at hl0
      have hmem : l + b ∈ Icc (l₀ + b) l₁ := mem_Icc.2 ⟨by omega, hlb⟩
      have hmem' : l + b ∈ Icc l₀ l₁ := mem_Icc.2 ⟨by omega, hlb⟩
      have hback : l + b - b = l := by ring
      have hξ := (hcomp (l + b) hlb b le_rfl (by omega) (by omega)).2
      have hdecl := hdec _ hmem
      rw [hback] at hξ hdecl
      have hEb := hE _ hmem'
      have hεb := hε _ hmem
      have ha : 1 + ‖ξ l‖ ≤ 1 + ‖ξ (l + b)‖ + B * E (l + b) := by
        have := norm_le_norm_add_norm_sub' (ξ l) (ξ (l + b))
        linarith
      have hstep : 1 + ‖ξ l‖ + D * E l ≤
          (1 + D * ε (l + b)) * (1 + ‖ξ (l + b)‖ + D * E (l + b)) :=
        calc 1 + ‖ξ l‖ + D * E l
            ≤ (1 + ‖ξ (l + b)‖ + B * E (l + b))
              + D * (ϑ ^ b * E (l + b) + ε (l + b) * (1 + ‖ξ (l + b)‖)) :=
              add_le_add ha (mul_le_mul_of_nonneg_left hdecl hD0)
          _ = 1 + ‖ξ (l + b)‖ + (B + D * ϑ ^ b) * E (l + b)
              + D * ε (l + b) * (1 + ‖ξ (l + b)‖) := by ring
          _ ≤ 1 + ‖ξ (l + b)‖ + D * E (l + b)
              + D * ε (l + b) * (1 + ‖ξ (l + b)‖ + D * E (l + b)) := by
              rw [hDeq]
              exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
                (le_add_of_nonneg_right (mul_nonneg hD0 hEb)) (mul_nonneg hD0 hεb))
          _ = _ := by ring
      calc 1 + ‖ξ l‖ + D * E l
          ≤ Real.exp (D * ε (l + b)) * (M * Real.exp (D * ∑ j ∈ Icc (l + b + b) l₁, ε j)) := by
            refine hstep.trans (mul_le_mul ?_ ih ?_ (Real.exp_nonneg _))
            · rw [add_comm]; exact Real.add_one_le_exp _
            · have := mul_nonneg hD0 hEb
              positivity
        _ = M * Real.exp (D * (ε (l + b) + ∑ j ∈ Icc (l + b + b) l₁, ε j)) := by
            rw [mul_add, Real.exp_add]; ring
        _ ≤ M * Real.exp (D * ∑ j ∈ Icc (l + b) l₁, ε j) := by
            gcongr
            exact iterSeq_peel (by omega) hlb fun j hj =>
              hε j (Icc_subset_Icc_left (by omega) hj)
  have ha : ∀ l ∈ Icc l₀ l₁, 1 + ‖ξ l‖ ≤ P := by
    intro l hmem
    have hmem' := mem_Icc.1 hmem
    have h1 : 1 + ‖ξ l‖ ≤ 1 + ‖ξ l‖ + D * E l :=
      le_add_of_nonneg_right (mul_nonneg hD0 (hE l hmem))
    refine (h1.trans (hΦ l hmem)).trans ?_
    have hsum : ∑ j ∈ Icc (l + b) l₁, ε j ≤ ς :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (by omega)) fun j hj _ => hε j hj
    have hsum0 : 0 ≤ ∑ j ∈ Icc (l + b) l₁, ε j :=
      sum_nonneg fun j hj => hε j (Icc_subset_Icc_left (by omega) hj)
    have hC₂C : C₂ ≤ C' := by linarith
    have hDC : D ≤ C' := by linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_right hC₂C (by positivity))
      (Real.exp_le_exp.2 (mul_le_mul hDC hsum hsum0 hC'0)) (Real.exp_nonneg _) (by positivity)
  have hP0 : 0 ≤ P := by
    have : 1 + ‖ξ l₁‖ ≤ P := ha _ (right_mem_Icc.2 hl)
    exact le_trans (by positivity) this
  -- second conclusion, at every scale of the chain
  have hEl : ∀ l ∈ Icc l₀ l₁, E l ≤ (ϑ ^ b)⁻¹ *
      (A * (ϑ ^ (l₁ - l) * E l₁) + P * ∑ j ∈ Icc (l + b) l₁, ϑ ^ (j - l) * ε j) := by
    refine iterSeq_down (b := b) (by omega) (fun l hmem h => ?_) (fun l hl0 hlb ih => ?_)
    · have hlmem := mem_Icc.1 hmem
      rw [Icc_eq_empty (by omega), sum_empty, mul_zero, add_zero, le_inv_mul_iff₀ hϑb0]
      have hpow : ϑ ^ b ≤ ϑ ^ (l₁ - l) := by
        rw [← zpow_natCast]
        exact zpow_le_zpow_right_of_le_one₀ hϑ0 hϑ1.le (by omega)
      calc ϑ ^ b * E l ≤ ϑ ^ (l₁ - l) * (A * E l₁) :=
            mul_le_mul hpow (htop l hmem h).1 (hE l hmem) (zpow_nonneg hϑ0.le _)
        _ = A * (ϑ ^ (l₁ - l) * E l₁) := by ring
    · rw [mem_Icc] at hl0
      have hmem : l + b ∈ Icc (l₀ + b) l₁ := mem_Icc.2 ⟨by omega, hlb⟩
      have hmem' : l + b ∈ Icc l₀ l₁ := mem_Icc.2 ⟨by omega, hlb⟩
      have hback : l + b - b = l := by ring
      have hdecl := hdec _ hmem
      rw [hback] at hdecl
      have hz : ∀ j : ℤ, ϑ ^ (j - l) = ϑ ^ b * ϑ ^ (j - (l + b)) := fun j => by
        rw [← zpow_natCast ϑ b, ← zpow_add₀ hϑ0.ne']
        congr 1
        ring
      have hsum : ε (l + b) + ∑ j ∈ Icc (l + b + b) l₁, ϑ ^ (j - (l + b)) * ε j ≤
          (ϑ ^ b)⁻¹ * ∑ j ∈ Icc (l + b) l₁, ϑ ^ (j - l) * ε j := by
        simp_rw [hz, mul_assoc]
        rw [← mul_sum, inv_mul_cancel_left₀ hϑb0.ne']
        have := iterSeq_peel (f := fun j => ϑ ^ (j - (l + b)) * ε j) (l := l) (b := b)
          (top := l₁) (by omega) hlb fun j hj =>
            mul_nonneg (zpow_nonneg hϑ0.le _) (hε j (Icc_subset_Icc_left (by omega) hj))
        simpa using this
      calc E l ≤ ϑ ^ b * E (l + b) + ε (l + b) * (1 + ‖ξ (l + b)‖) := hdecl
        _ ≤ ϑ ^ b * ((ϑ ^ b)⁻¹ * (A * (ϑ ^ (l₁ - (l + b)) * E l₁)
              + P * ∑ j ∈ Icc (l + b + b) l₁, ϑ ^ (j - (l + b)) * ε j))
            + ε (l + b) * P :=
            add_le_add (mul_le_mul_of_nonneg_left ih hϑb0.le)
              (mul_le_mul_of_nonneg_left (ha _ hmem') (hε _ hmem))
        _ = A * (ϑ ^ (l₁ - (l + b)) * E l₁)
              + P * (ε (l + b) + ∑ j ∈ Icc (l + b + b) l₁, ϑ ^ (j - (l + b)) * ε j) := by
            rw [mul_inv_cancel_left₀ hϑb0.ne']; ring
        _ ≤ A * (ϑ ^ (l₁ - (l + b)) * E l₁)
              + P * ((ϑ ^ b)⁻¹ * ∑ j ∈ Icc (l + b) l₁, ϑ ^ (j - l) * ε j) := by gcongr
        _ = _ := by
            rw [hz l₁]
            field_simp
  have hbound : ∀ l ∈ Icc l₀ l₁, E l ≤
      C₁ * (ϑ ^ (l₁ - l) * E l₁ + P * ∑ j ∈ Icc (l + b) l₁, ϑ ^ (j - l) * ε j) := by
    intro l hmem
    have hmem' := mem_Icc.1 hmem
    have hS : 0 ≤ P * ∑ j ∈ Icc (l + b) l₁, ϑ ^ (j - l) * ε j :=
      mul_nonneg hP0 <| sum_nonneg fun j hj =>
        mul_nonneg (zpow_nonneg hϑ0.le _) (hε j (Icc_subset_Icc_left (by omega) hj))
    refine (hEl l hmem).trans ?_
    rw [hC₁, mul_assoc (ϑ ^ b)⁻¹, mul_add A]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_mul_of_one_le_left hS hA1))
      (inv_nonneg.2 hϑb0.le)
  refine ⟨ha, ?_, ?_⟩
  · refine (hbound l₀ (left_mem_Icc.2 hl)).trans (mul_le_mul_of_nonneg_right (by linarith) ?_)
    exact add_nonneg (mul_nonneg (zpow_nonneg hϑ0.le _) hE1) <| mul_nonneg hP0 <|
      sum_nonneg fun j hj => mul_nonneg (zpow_nonneg hϑ0.le _) (hε j hj)
  -- third conclusion: sum the second over the scales and telescope the slopes
  have hsumE : ∑ l ∈ Icc l₀ l₁, E l ≤ C₁ * (1 - ϑ)⁻¹ * (E l₁ + P * ς) := by
    have h1 : ∑ l ∈ Icc l₀ l₁, ϑ ^ (l₁ - l) * E l₁ ≤ (1 - ϑ)⁻¹ * E l₁ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (iterSeq_geom_le hϑ0 hϑ1 l₁ _ fun l h => (mem_Icc.1 h).2) hE1
    have h2 : ∑ l ∈ Icc l₀ l₁, ∑ j ∈ Icc (l + b) l₁, ϑ ^ (j - l) * ε j ≤ (1 - ϑ)⁻¹ * ς := by
      rw [sum_comm' (t' := Icc (l₀ + b) l₁) (s' := fun j => Icc l₀ (j - b))
        (fun l j => by simp only [mem_Icc]; omega), mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (iterSeq_geom_le hϑ0 hϑ1 j _ fun l h => by have := (mem_Icc.1 h).2; omega) (hε j hj)
    calc ∑ l ∈ Icc l₀ l₁, E l
        ≤ ∑ l ∈ Icc l₀ l₁,
            C₁ * (ϑ ^ (l₁ - l) * E l₁ + P * ∑ j ∈ Icc (l + b) l₁, ϑ ^ (j - l) * ε j) :=
          sum_le_sum hbound
      _ = C₁ * (∑ l ∈ Icc l₀ l₁, ϑ ^ (l₁ - l) * E l₁
            + P * ∑ l ∈ Icc l₀ l₁, ∑ j ∈ Icc (l + b) l₁, ϑ ^ (j - l) * ε j) := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum _ _ P]
      _ ≤ C₁ * ((1 - ϑ)⁻¹ * E l₁ + P * ((1 - ϑ)⁻¹ * ς)) := by gcongr
      _ = C₁ * (1 - ϑ)⁻¹ * (E l₁ + P * ς) := by ring
  have hξsum : ‖ξ l₀ - ξ l₁‖ ≤ c * ∑ l ∈ Icc l₀ l₁, E l := by
    have key : ∀ m, l₀ ≤ m → m ≤ l₁ → ‖ξ l₀ - ξ m‖ ≤ c * ∑ l ∈ Icc l₀ m, E l := by
      intro m hm
      induction m, hm using Int.leInduction with
      | base =>
        intro h
        simpa using mul_nonneg hc0 (hE l₀ (left_mem_Icc.2 h))
      | succ m hm ih =>
        intro h
        have hstep := hslope' (m + 1) (mem_Ioc.2 ⟨by omega, h⟩)
        rw [add_sub_cancel_right] at hstep
        rw [← insert_Icc_right_eq_Icc_add_one (by omega : l₀ ≤ m + 1),
          sum_insert (by simp), mul_add, add_comm (c * E (m + 1))]
        exact (norm_sub_le_norm_sub_add_norm_sub _ (ξ m) _).trans
          (add_le_add (ih (by omega)) hstep)
    exact key l₁ hl le_rfl
  have hrhs : 0 ≤ E l₁ + P * ς := add_nonneg hE1 (mul_nonneg hP0 hς0)
  calc ∑ l ∈ Icc l₀ l₁, E l + ‖ξ l₀ - ξ l₁‖
      ≤ (1 + c) * ∑ l ∈ Icc l₀ l₁, E l := by linarith
    _ ≤ (1 + c) * (C₁ * (1 - ϑ)⁻¹ * (E l₁ + P * ς)) :=
        mul_le_mul_of_nonneg_left hsumE (by linarith)
    _ = C₃ * (E l₁ + P * ς) := by rw [hC₃]; ring
    _ ≤ C' * (E l₁ + P * ς) := mul_le_mul_of_nonneg_right (by linarith) hrhs

end AnomalousScaling.TwoLevel
