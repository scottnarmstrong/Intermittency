module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The scales of the tilted blocks

Section 11, Step 6b (`12-order.tex:280–284`): `S` blocks of `L_act` active shells, with period
`P_b = L_act + D_sp`. For `0 ≤ j ≤ S` the last and the first active shell are
`k_j^+ = -3 - L_s - (S - j) P_b` and `k_j^- = k_j^+ - L_act + 1`, the fine cutoff is
`r_j = k_j^- - J - L_hom` and the cube of the block has the scale `l_j = k_j^+ + L_s`. The file
contains the inequalities between these scales and the number of the active shells.
-/

public section

namespace QuenchedIntermittency.OrderTiltEvent

/-- The integers `L_act`, `L_s`, `J`, `L_hom`, `D_sp` and the number `S` of the blocks. -/
structure BlockScales where
  /-- the number of the active shells of a block -/
  act : ℤ
  /-- the distance of the cube of a block to its last active shell -/
  outer : ℤ
  /-- the distance of the inner cube to the first active shell -/
  inner : ℤ
  /-- the distance of the fine cutoff to the inner cube -/
  hom : ℤ
  /-- the length of the spacer between two blocks -/
  spacer : ℤ
  /-- the number of the blocks -/
  count : ℕ

namespace BlockScales

variable (G : BlockScales)

/-- The period `P_b = L_act + D_sp`. -/
@[expose] def period : ℤ := G.act + G.spacer

/-- The last active shell `k_j^+`. -/
@[expose] def last (j : ℤ) : ℤ := -3 - G.outer - (G.count - j) * G.period

/-- The first active shell `k_j^-`. -/
@[expose] def first (j : ℤ) : ℤ := G.last j - G.act + 1

/-- The scale `k_j^- - J` of the inner cube `V_j`. -/
@[expose] def innerScale (j : ℤ) : ℤ := G.first j - G.inner

/-- The fine cutoff `r_j`. -/
@[expose] def cutoff (j : ℤ) : ℤ := G.innerScale j - G.hom

/-- The scale `l_j` of the cube `W_j`. -/
@[expose] def outerScale (j : ℤ) : ℤ := G.last j + G.outer

/-- The active shells `⋃_{1 ≤ j ≤ S} [k_j^-, k_j^+]`. -/
@[expose] def active : Finset ℤ :=
  (Finset.Icc (1 : ℤ) G.count).biUnion fun j ↦ Finset.Icc (G.first j) (G.last j)

/-- The number `S = ⌊(N_t - L_s - 3)/P_b⌋` of the blocks above the scale `-N_t`. -/
@[expose] def maxCount (act outer spacer Nt : ℤ) : ℕ := ((Nt - outer - 3) / (act + spacer)).toNat

theorem last_sub_one (j : ℤ) : G.last (j - 1) = G.last j - G.period := by
  unfold last; ring

theorem outerScale_sub_one (j : ℤ) : G.outerScale (j - 1) = G.outerScale j - G.period := by
  unfold outerScale; rw [last_sub_one]; ring

/-- The upper cube `W_S^+` has the scale `-1`. -/
theorem outerScale_count : G.outerScale G.count + 2 = -1 := by
  unfold outerScale last; ring

/-- The length of the range of the scales of a block. -/
theorem outerScale_sub_cutoff (j : ℤ) :
    G.outerScale j - G.cutoff j = G.outer + G.act + G.inner + G.hom - 1 := by
  unfold outerScale cutoff innerScale first; ring

/-- The gap `k_j^- - J - l_{j-1} - 2 = D_sp - L_s - J - 1`. -/
theorem innerScale_sub_outerScale (j : ℤ) :
    G.innerScale j - G.outerScale (j - 1) - 2 = G.spacer - G.outer - G.inner - 1 := by
  rw [outerScale_sub_one]; unfold innerScale outerScale first period; ring

/-- The order of the scales of a block:
`l_{j-1} + 2 < r_j < k_j^- - J < k_j^- ≤ k_j^+ < l_j`. -/
theorem scales_lt (ho : 1 ≤ G.outer) (hi : 1 ≤ G.inner) (hh : 1 ≤ G.hom) (ha : 1 ≤ G.act)
    (hs : G.outer + G.inner + G.hom + 2 ≤ G.spacer) (j : ℤ) :
    G.outerScale (j - 1) + 2 < G.cutoff j ∧ G.cutoff j < G.innerScale j ∧
      G.innerScale j < G.first j ∧ G.first j ≤ G.last j ∧ G.last j < G.outerScale j := by
  have h := G.innerScale_sub_outerScale j
  unfold cutoff
  refine ⟨by lia, by lia, ?_, ?_, ?_⟩
  · unfold innerScale; lia
  · unfold first; lia
  · unfold outerScale; lia

theorem outerScale_mono (hP : 0 ≤ G.period) {j j' : ℤ} (h : j ≤ j') :
    G.outerScale j ≤ G.outerScale j' := by
  have h1 := mul_le_mul_of_nonneg_right h hP
  unfold outerScale last
  linarith only [h1]

/-- The blocks `(r_j, l_j]` have gaps at least `q`, if the spacer is long enough. -/
theorem outerScale_add_le_cutoff {q : ℤ} (hP : 0 ≤ G.period)
    (hs : G.outer + G.inner + G.hom + q ≤ G.spacer + 1) {j j' : ℤ} (h : j < j') :
    G.outerScale j + q ≤ G.cutoff j' := by
  have h1 := G.outerScale_mono hP (show j ≤ j' - 1 by lia)
  have h2 := G.innerScale_sub_outerScale j'
  unfold cutoff
  lia

theorem gap_pairwise {q : ℤ} (hP : 0 ≤ G.period)
    (hs : G.outer + G.inner + G.hom + q ≤ G.spacer + 1) :
    Pairwise fun j j' : Fin G.count ↦
      G.outerScale (j + 1) + q ≤ G.cutoff (j' + 1) ∨ G.outerScale (j' + 1) + q ≤ G.cutoff (j + 1) := by
  intro j j' hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact .inl (G.outerScale_add_le_cutoff hP hs (by have : (j : ℕ) < j' := h; lia))
  · exact .inr (G.outerScale_add_le_cutoff hP hs (by have : (j' : ℕ) < j := h; lia))

/-- The active shells of a block lie in the range `(r_j, l_j]`. -/
theorem Icc_subset_Ioc (ho : 0 ≤ G.outer) (hi : 0 ≤ G.inner) (hh : 1 ≤ G.hom) (j : ℤ) :
    Finset.Icc (G.first j) (G.last j) ⊆ Finset.Ioc (G.cutoff j) (G.outerScale j) := by
  intro k hk
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
  refine Finset.mem_Ioc.2 ⟨?_, ?_⟩
  · unfold cutoff innerScale; lia
  · unfold outerScale; lia

/-- In the range `(r_j, l_j]` of a block only its own shells are active. -/
theorem active_inter_Ioc (ho : 0 ≤ G.outer) (hi : 0 ≤ G.inner) (hh : 1 ≤ G.hom)
    (hP : 0 ≤ G.period) (hs : G.outer + G.inner + G.hom ≤ G.spacer + 1) {j : ℤ}
    (hj : j ∈ Finset.Icc (1 : ℤ) G.count) :
    G.active ∩ Finset.Ioc (G.cutoff j) (G.outerScale j) = Finset.Icc (G.first j) (G.last j) := by
  ext k
  simp only [active, Finset.mem_inter, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨j', -, hk'⟩, hk⟩
    have h1 := Finset.mem_Ioc.1 (G.Icc_subset_Ioc ho hi hh j' hk')
    have h2 := Finset.mem_Ioc.1 hk
    rcases lt_trichotomy j j' with h | rfl | h
    · have := G.outerScale_add_le_cutoff (q := 0) hP (by lia) h
      lia
    · exact hk'
    · have := G.outerScale_add_le_cutoff (q := 0) hP (by lia) h
      lia
  · exact fun hk ↦ ⟨⟨j, hj, hk⟩, G.Icc_subset_Ioc ho hi hh j hk⟩

/-- The active shells are at most `-3 - L_s`. -/
theorem le_of_mem_active (hP : 0 ≤ G.period) {k : ℤ} (hk : k ∈ G.active) : k ≤ -3 - G.outer := by
  obtain ⟨j, hj, hk⟩ := Finset.mem_biUnion.1 hk
  have h1 := (Finset.mem_Icc.1 hk).2
  have h2 := mul_nonneg (sub_nonneg.2 (Finset.mem_Icc.1 hj).2) hP
  unfold last at h1
  linarith only [h1, h2]

/-- **The number of the active shells** is `S L_act`. -/
theorem card_active (ha : 0 ≤ G.act) (hs : 0 ≤ G.spacer) :
    (G.active.card : ℤ) = G.count * G.act := by
  have hP : 0 ≤ G.period := add_nonneg ha hs
  unfold active
  rw [Finset.card_biUnion]
  · have h1 (j : ℤ) : (Finset.Icc (G.first j) (G.last j)).card = G.act.toNat := by
      rw [Int.card_Icc]; unfold first; congr 1; ring
    simp only [h1, Finset.sum_const, Int.card_Icc, smul_eq_mul]
    push_cast
    rw [Int.toNat_of_nonneg ha]
    simp
  · intro j _ j' _ hne
    have key {i i' : ℤ} (h : i < i') : G.last i < G.first i' := by
      have h1 := mul_le_mul_of_nonneg_right (show i ≤ i' - 1 by lia) hP
      unfold first last period at *
      linarith only [h1, hs]
    refine Finset.disjoint_left.2 ?_
    intro k hk hk'
    have h1 := Finset.mem_Icc.1 hk
    have h2 := Finset.mem_Icc.1 hk'
    rcases lt_or_gt_of_ne hne with h | h
    · have := key h; lia
    · have := key h; lia

/-- With the largest number of blocks, `l_0 + N_t ∈ [L_s, L_s + P_b)`. -/
theorem outerScale_zero_mem {Nt : ℤ} (hP : 0 < G.period) (hN : G.outer + 3 ≤ Nt)
    (hS : G.count = maxCount G.act G.outer G.spacer Nt) :
    G.outerScale 0 + Nt ∈ Set.Ico G.outer (G.outer + G.period) := by
  have h0 : 0 ≤ (Nt - G.outer - 3) / G.period := Int.ediv_nonneg (by lia) hP.le
  have hS' : (G.count : ℤ) = (Nt - G.outer - 3) / G.period := by
    rw [hS, maxCount]
    exact Int.toNat_of_nonneg h0
  have h1 := Int.emod_add_mul_ediv (Nt - G.outer - 3) G.period
  have h2 := Int.emod_nonneg (Nt - G.outer - 3) hP.ne'
  have h3 := Int.emod_lt_of_pos (Nt - G.outer - 3) hP
  have h4 : G.outerScale 0 = -3 - G.period * ((Nt - G.outer - 3) / G.period) := by
    unfold outerScale last; rw [hS']; ring
  rw [h4]
  exact ⟨by linarith only [h1, h2], by linarith only [h1, h3]⟩

/-- The number of the blocks is at most `N_t/P_b`. -/
theorem count_mul_period_le {Nt : ℤ} (hP : 0 < G.period) (ho : 0 ≤ G.outer)
    (hN : G.outer + 3 ≤ Nt) (hS : G.count = maxCount G.act G.outer G.spacer Nt) :
    (G.count : ℤ) * G.period ≤ Nt := by
  have h := (G.outerScale_zero_mem hP hN hS).1
  unfold outerScale last at h
  linarith only [h, ho]

/-- **The density of the active shells**: `#𝓘 ≥ θ (N_t - L_s - 3 - P_b)` for `θ = L_act/P_b`. -/
theorem le_card_active {Nt : ℤ} (ha : 0 ≤ G.act) (hs : 0 ≤ G.spacer) (hP : 0 < G.period)
    (hN : G.outer + 3 ≤ Nt) (hS : G.count = maxCount G.act G.outer G.spacer Nt) :
    (G.act : ℝ) / G.period * ((Nt : ℝ) - G.outer - 3 - G.period) ≤ G.active.card := by
  have h := (G.outerScale_zero_mem hP hN hS).2
  unfold outerScale last at h
  have h1 : (Nt : ℝ) - G.outer - 3 - G.period ≤ G.count * G.period := by
    have : Nt - G.outer - 3 - G.period ≤ G.count * G.period := by linarith only [h]
    exact_mod_cast this
  have hP' : (0 : ℝ) < G.period := by exact_mod_cast hP
  have ha' : (0 : ℝ) ≤ G.act := by exact_mod_cast ha
  have h2 : (G.active.card : ℝ) = G.count * G.act := by exact_mod_cast G.card_active ha hs
  rw [h2]
  calc _ ≤ (G.act : ℝ) / G.period * (G.count * G.period) := by gcongr
    _ = _ := by field_simp

end BlockScales

end QuenchedIntermittency.OrderTiltEvent
