module

public import IntermittentField.Frozen.Defs.cubeError
import AnomalousScaling.Prelim.Count.Count
import IntermittentField.Frozen.pathError_eq_cubeError

/-! Proof of the theorem `IntermittentField.card_badScales_tail` (Lemma 8.2, (8.4),
`sections/05-dissipation.tex:36-39`, proof `:43`): AZ `pre_count` (Lemma 5.4(a), first clause) with
`T = ∅`, `R = 1`, `ε/2`, `ϑ = t / (i - j + 1)`; if `t > i - j + 1` the event is empty. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

variable {d : ℕ}

theorem card_badScales_tail (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ Cε γε : ℝ, 1 ≤ Cε ∧ 0 < γε ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γε →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (m : ℤ) (x : Vec d) (j i : ℤ), j ≤ i → i ≤ m →
    ∀ t : ℝ, Cε * γ * ((i : ℝ) - j + 1) ≤ t →
      M.P.toMeasure {ω | t < ((((Finset.Icc j i).filter fun l ↦
          ε < cubeError M m x l (1 / 32) ω).card : ℕ) : ℝ)} ≤
        ENNReal.ofReal (2 * Real.exp (-(t / (Cε * γ)))) :=
by
  intro ε hε0 hε1
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, γ₀, hC, hγ₀, h⟩ := pre_count d hd cstar (ε / 2) hcstar.1 ⟨by linarith, by linarith⟩
  refine ⟨C, γ₀, hC, hγ₀, fun γ hγ hγγ₀ M hM hrot m x j i hji him t ht ↦ ?_⟩
  have hN : (0 : ℝ) < (i : ℝ) - j + 1 := by
    have : (j : ℝ) ≤ i := by exact_mod_cast hji
    linarith
  have hCγ : 0 < C * γ := mul_pos (by linarith) hγ
  have ht0 : 0 < t := lt_of_lt_of_le (mul_pos hCγ hN) ht
  by_cases hbig : (i : ℝ) - j + 1 < t
  · have hcard (ω : ℤ → ShellField d) : (((Finset.Icc j i).filter fun l ↦
        ε < cubeError M m x l (1 / 32) ω).card : ℝ) ≤ (i : ℝ) - j + 1 := by
      have h1 := (Finset.card_filter_le (Finset.Icc j i) fun l ↦ ε < cubeError M m x l (1 / 32) ω)
      rw [Int.card_Icc] at h1
      have h2 : ((i + 1 - j).toNat : ℝ) = (i : ℝ) - j + 1 := by
        have : ((i + 1 - j).toNat : ℤ) = i + 1 - j := Int.toNat_of_nonneg (by omega)
        have := congrArg (fun z : ℤ ↦ (z : ℝ)) this
        push_cast at this
        linarith
      exact (Nat.cast_le.2 h1).trans_eq h2
    have : {ω | t < ((((Finset.Icc j i).filter fun l ↦
        ε < cubeError M m x l (1 / 32) ω).card : ℕ) : ℝ)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω ↦ absurd (hbig.trans hω) (not_lt.2 (hcard ω))
    rw [this, measure_empty]
    exact zero_le
  · push Not at hbig
    have hϑ : t / ((i : ℝ) - j + 1) ∈ Set.Icc (C * γ) 1 :=
      ⟨(le_div_iff₀ hN).2 ht, (div_le_one hN).2 hbig⟩
    have h1 := (h γ M hM hrot hγγ₀ ∅ 1 (one_mem _)).1 x j i hji _ hϑ
    rw [div_mul_cancel₀ _ hN.ne'] at h1
    refine le_trans (measure_mono fun ω hω ↦ ?_) (h1.trans (le_of_eq ?_))
    · simp only [Set.mem_ofPred_eq] at hω ⊢
      refine lt_of_lt_of_le hω (Nat.cast_le.2 (Finset.card_le_card fun l hl ↦ ?_))
      simp only [Finset.mem_filter] at hl ⊢
      refine ⟨hl.1, m, (Finset.mem_Icc.1 hl.1).2.trans him, ?_⟩
      rw [pathError_eq_cubeError M ∅ ω x ((Finset.mem_Icc.1 hl.1).2.trans him), pathCentre_empty]
      linarith [hl.2]
    · rw [neg_div]

end IntermittentField.Provider
