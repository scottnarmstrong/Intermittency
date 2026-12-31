module

public import Mathlib.Probability.Independence.Basic
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.NormNum

/-! # Counting failed tests on a cell path

The independent-test bound and the count of good scales in Step 3 of Theorem 3.1
(`05-lower.tex:34`). The underlying measure can be on the probability extension
on which the tests are performed.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal

namespace QuenchedIntermittency

/-- At least `r` failures require all the events in some `r`-element subset to occur. -/
theorem qilowB_failure_count {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {E : ι → Set Ω} (hE : ∀ i, MeasurableSet (E i))
    (hind : iIndepSet E μ) {q : ℝ≥0∞} (hq : ∀ i, μ (E i) ≤ q) (r : ℕ) :
    μ {ω | r ≤ (Finset.univ.filter fun i : ι ↦ ω ∈ E i).card} ≤
      2 ^ Fintype.card ι * q ^ r := by
  classical
  let S := (Finset.univ : Finset ι).powersetCard r
  have hsub : {ω | r ≤ (Finset.univ.filter fun i : ι ↦ ω ∈ E i).card} ⊆
      ⋃ I ∈ S, ⋂ i ∈ I, E i := by
    intro ω hω
    obtain ⟨I, hI, hc⟩ := Finset.exists_subset_card_eq hω
    exact Set.mem_iUnion₂.2 ⟨I, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hc⟩,
      Set.mem_iInter₂.2 fun i hi ↦ (Finset.mem_filter.1 (hI hi)).2⟩
  have hcard : S.card ≤ 2 ^ Fintype.card ι := by
    simpa only [Finset.card_powerset, Finset.card_univ] using
      Finset.card_le_card (show S ⊆ Finset.univ.powerset from
        fun I hI ↦ Finset.mem_powerset.2 (Finset.mem_powersetCard.1 hI).1)
  calc
    _ ≤ μ (⋃ I ∈ S, ⋂ i ∈ I, E i) := measure_mono hsub
    _ ≤ ∑ I ∈ S, μ (⋂ i ∈ I, E i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _I ∈ S, q ^ r := Finset.sum_le_sum fun I hI ↦ by
      rw [(iIndepSet_iff_meas_biInter hE).1 hind I, ← (Finset.mem_powersetCard.1 hI).2]
      simpa only [Finset.prod_const] using
        (Finset.prod_le_prod (s := I) fun i _ ↦ hq i)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) bot_le

private theorem qilowB_test_factor (T : ℕ) :
    (2 : ℝ≥0∞) ^ T * (1 / 100) ^ (4 * T / 5 + 1) ≤ (1 / 9) ^ T := by
  have hr : 2 * T ≤ 3 * (4 * T / 5 + 1) := by omega
  have h : ((18 : ℝ≥0) ^ T) ^ 3 ≤ ((100 : ℝ≥0) ^ (4 * T / 5 + 1)) ^ 3 := by
    rw [← pow_mul, ← pow_mul, mul_comm T 3, pow_mul]
    calc
      _ ≤ ((100 : ℝ≥0) ^ 2) ^ T := pow_le_pow_left' (by norm_num) _
      _ = (100 : ℝ≥0) ^ (2 * T) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right' (by norm_num) (by omega)
  have h' : (18 : ℝ≥0) ^ T ≤ (100 : ℝ≥0) ^ (4 * T / 5 + 1) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide)).1 h
  have h'' : (2 : ℝ≥0) ^ T * (1 / 100) ^ (4 * T / 5 + 1) ≤ (1 / 9) ^ T := by
    rw [div_pow, div_pow, one_pow, one_pow, mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
    simpa only [show (2 : ℝ≥0) * 9 = 18 by norm_num] using h'
  have h9 := ENNReal.coe_div (p := (1 : ℝ≥0)) (r := 9) (by norm_num)
  have h100 := ENNReal.coe_div (p := (1 : ℝ≥0)) (r := 100) (by norm_num)
  simpa only [ENNReal.coe_mul, ENNReal.coe_pow, h9, h100, ENNReal.coe_one,
    ENNReal.coe_ofNat] using ENNReal.coe_le_coe.2 h''

/-- For a fixed base cell, fewer than one tenth of the scales are good with probability
at most `3 · 3⁻²ᵀ`. The two top failures can depend on each other and on the tests.
The a.e. implication is the per-scale comparison between the resampled test and the
original good-cell event. All events are on the same probability extension. -/
theorem qilowB_bad_of_cells {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : ℕ}
    (A B E G : Fin T → Set Ω)
    (hE : ∀ t, MeasurableSet (E t)) (hind : iIndepSet E μ)
    (hEsmall : ∀ t, μ (E t) ≤ 1 / 100)
    (hA : μ {ω | T < 20 * (Finset.univ.filter fun t ↦ ω ∈ A t).card} ≤ (1 / 9) ^ T)
    (hB : μ {ω | T < 20 * (Finset.univ.filter fun t ↦ ω ∈ B t).card} ≤ (1 / 9) ^ T)
    (hgood : ∀ᵐ ω ∂μ, ∀ t, ω ∉ A t → ω ∉ B t → ω ∉ E t → ω ∈ G t) :
    μ {ω | 10 * (Finset.univ.filter fun t ↦ ω ∈ G t).card < T} ≤ 3 * (1 / 9) ^ T := by
  classical
  let FA := {ω | T < 20 * (Finset.univ.filter fun t ↦ ω ∈ A t).card}
  let FB := {ω | T < 20 * (Finset.univ.filter fun t ↦ ω ∈ B t).card}
  let FE := {ω | 4 * T / 5 + 1 ≤ (Finset.univ.filter fun t ↦ ω ∈ E t).card}
  have hFE : μ FE ≤ (1 / 9) ^ T := by
    refine le_trans (qilowB_failure_count hE hind hEsmall _) ?_
    simpa only [Fintype.card_fin] using qilowB_test_factor T
  have hsub : ∀ᵐ ω ∂μ, ω ∈ {ω | 10 * (Finset.univ.filter fun t ↦ ω ∈ G t).card < T} →
      ω ∈ (FA ∪ FB) ∪ FE := by
    filter_upwards [hgood] with ω hg hbad
    by_contra! h
    let a := Finset.univ.filter fun t ↦ ω ∈ A t
    let b := Finset.univ.filter fun t ↦ ω ∈ B t
    let e := Finset.univ.filter fun t ↦ ω ∈ E t
    let g := Finset.univ.filter fun t ↦ ω ∈ G t
    have hcover : (Finset.univ : Finset (Fin T)) ⊆ (a ∪ b ∪ e) ∪ g := by
      intro t _
      simp only [a, b, e, g, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases ha : ω ∈ A t
      · exact Or.inl (Or.inl (Or.inl ha))
      by_cases hb : ω ∈ B t
      · exact Or.inl (Or.inl (Or.inr hb))
      by_cases he : ω ∈ E t
      · exact Or.inl (Or.inr he)
      exact Or.inr (hg t ha hb he)
    have hcard : T ≤ a.card + b.card + e.card + g.card := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        (Finset.card_le_card hcover).trans
          ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
              (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
    change 10 * g.card < T at hbad
    rcases (not_or.1 ((not_or.1 h).1)) with ⟨ha, hb⟩
    change ¬ T < 20 * a.card at ha
    change ¬ T < 20 * b.card at hb
    have he := (not_or.1 h).2
    change ¬ 4 * T / 5 + 1 ≤ e.card at he
    omega
  calc
    _ ≤ μ ((FA ∪ FB) ∪ FE) := measure_mono_ae hsub
    _ ≤ μ FA + μ FB + μ FE :=
      (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ _ := by
      rw [show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
      exact add_le_add (add_le_add hA hB) hFE

end QuenchedIntermittency
