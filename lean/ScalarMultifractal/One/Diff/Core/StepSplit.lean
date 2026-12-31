module

public import ScalarMultifractal.One.Diff.Core.RungSum
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.One.Diff.Moments.Annulus

/-! # The split of the new super-block over the ladder (Section 14.2, Step 6)

Source: `sections/14b-one.tex:497-509`. The weighted trace of `n + 1` super-blocks on `G_top` is that of `n`
super-blocks plus the contributions of the event that the rung `0` is good, of the events that the rung `j` is
the first good one, `1 ≤ j < J`, and of the event that the rungs below `J` are bad. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField
open ScalarMultifractal.Levels.Parent ScalarMultifractal.One.Diff.Moments
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Core

variable {d : ℕ} {G : BlockGrid} {d₁ : ℕ} {F : ℕ → Vec d → Set (ℤ → ShellField d)} {a : ℝ≥0∞}

/-- The indicator of a measurable event. -/
private theorem measurable_ind {M : ABKModel d} {S : Set (ℤ → ShellField d)}
    (hS : MeasurableSet[completedSigma M] S) :
    Measurable[completedSigma M] (S.indicator (1 : (ℤ → ShellField d) → ℝ≥0∞)) := by
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  exact measurable_one.indicator hS

private theorem measurable_coreWeight_completed (M : ABKModel d)
    (hFm : ∀ t x, MeasurableSet[completedSigma M] (F t x)) (n : ℕ) (x : Vec d) :
    Measurable[completedSigma M] (coreWeight a G d₁ F n x) := by
  refine Finset.measurable_fun_prod (m := completedSigma M) _ fun t _ ↦ ?_
  have h2 := hFm t x
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  exact measurable_const.add (measurable_const.mul
    ((measurable_one (α := ℝ≥0∞)).indicator ((MeasurableSet.const _).inter h2)))

/-- The event that all the rungs below `J` are bad, on `E`. -/
@[expose] def allBad [NeZero d] (M : ABKModel d) (γ : ℝ) (d₁ : ℕ) (x : Vec d) (l : ℤ) (Ke Kh : ℝ)
    (E : Set (ℤ → ShellField d)) (J : ℕ) : Set (ℤ → ShellField d) :=
  {ω | ω ∈ E ∧ ∀ m < J, ω ∉ goodRung M γ d₁ x Ke Kh (rung l d₁ m)}

private theorem measurableSet_goodRung_completed [NeZero d] (M : ABKModel d) (γ : ℝ) (x : Vec d) (Ke Kh : ℝ) (i : ℤ) :
    MeasurableSet[completedSigma M] (goodRung M γ d₁ x Ke Kh i) :=
  ladderSigma_le M d₁ x i _ (measurableSet_goodRung M γ x Ke Kh i)

private theorem measurableSet_forall_bad [NeZero d] (M : ABKModel d) (γ : ℝ) (x : Vec d) (l : ℤ) (Ke Kh : ℝ) (J : ℕ) :
    MeasurableSet[completedSigma M] {ω | ∀ m < J, ω ∉ goodRung M γ d₁ x Ke Kh (rung l d₁ m)} := by
  have h1 : {ω | ∀ m < J, ω ∉ goodRung M γ d₁ x Ke Kh (rung l d₁ m)} =
      ⋂ m, ⋂ (_ : m < J), (goodRung M γ d₁ x Ke Kh (rung l d₁ m))ᶜ := by ext; simp
  rw [h1]
  exact @MeasurableSet.iInter _ _ (completedSigma M) _ _ fun m ↦ @MeasurableSet.iInter _ _ (completedSigma M) _ _
    fun _ ↦ (measurableSet_goodRung_completed M γ x Ke Kh _).compl

/-- The split over the ladder, pointwise. -/
private theorem split_le [NeZero d] (M : ABKModel d) (γ : ℝ) (x : Vec d) (l : ℤ) (Ke Kh : ℝ)
    (E : Set (ℤ → ShellField d)) (J : ℕ) (ω : ℤ → ShellField d) {W S V : ℝ≥0∞} {T : ℕ → ℝ≥0∞} {δ : ℝ≥0∞} (hδ : δ ≤ 1)
    (hT : ∀ j, S ≤ T j) (hV : S ≤ V) :
    E.indicator 1 ω * (W * δ * S) ≤
      E.indicator 1 ω * (W * δ * ((goodRung M γ d₁ x Ke Kh (rung l d₁ 0)).indicator 1 ω * S)) +
      (∑ j ∈ Finset.Ico 1 J, E.indicator 1 ω * W * (firstGood M γ d₁ x l Ke Kh j).indicator 1 ω * T j +
        W * ((allBad M γ d₁ x l Ke Kh E J).indicator 1 ω * V)) := by
  classical
  by_cases hE : ω ∈ E
  swap
  · simp [hE]
  have hWS : W * δ * S ≤ W * S := mul_le_mul_left (mul_le_of_le_one_right' hδ) _
  by_cases h0 : ω ∈ goodRung M γ d₁ x Ke Kh (rung l d₁ 0)
  · refine le_add_right ?_
    simp [h0]
  by_cases hex : ∃ j, j < J ∧ ω ∈ goodRung M γ d₁ x Ke Kh (rung l d₁ j)
  · obtain ⟨h1, h2⟩ := Nat.find_spec hex
    set j := Nat.find hex
    have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.2 fun h ↦ h0 (by rw [h] at h2; exact h2)
    have h3 : ω ∈ firstGood M γ d₁ x l Ke Kh j :=
      ⟨h2, fun m hm hm' ↦ Nat.find_min hex hm ⟨hm.trans h1, hm'⟩⟩
    refine le_add_left (le_add_right (le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le)
      (Finset.mem_Ico.2 ⟨hj1, h1⟩))))
    rw [Set.indicator_of_mem h3, Set.indicator_of_mem hE, Pi.one_apply, one_mul, one_mul, mul_one]
    exact hWS.trans (mul_le_mul_right (hT j) _)
  · push Not at hex
    refine le_add_left (le_add_left ?_)
    rw [Set.indicator_of_mem (show ω ∈ allBad M γ d₁ x l Ke Kh E J from ⟨hE, hex⟩), Set.indicator_of_mem hE,
      Pi.one_apply, one_mul, one_mul]
    exact hWS.trans (mul_le_mul_right hV _)

/-- **The split of the new super-block.** -/
theorem lintegral_coreTrace_succ_le [NeZero d] {γ c₂ Ke Kh : ℝ} (M : ABKModel d) (ha : a ≠ ∞) (hs : G.s₁ ≤ G.M)
    (hs1 : 1 ≤ G.s₁) (hF : ∀ t x y, cellOf (G.buf t) x = cellOf (G.buf t) y → F t x = F t y)
    (hFm : ∀ t x, MeasurableSet[completedSigma M] (F t x)) (n J : ℕ) {L : ℤ} {N : ℕ}
    (hL : L = G.top n - 2) (hN : N = G.M * G.H)
    (hJ : ∀ j < J, rung (G.top n) d₁ j ≤ topScale d₁ (d₁ + 4) G.r) :
    ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M).indicator 1 ω * coreTrace M a G d₁ F (n + 1) ω ∂completedLaw M ≤
      ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M).indicator 1 ω * coreTrace M a G d₁ F n ω ∂completedLaw M +
      a * (∑ z ∈ (finite_cellIndex d L (-2)).toFinset, ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M).indicator 1 ω *
          (coreWeight a G d₁ F n (latticePt L z) ω * {_ω | deepMask G d₁ n (latticePt L z)}.indicator 1 ω *
            ((goodRung M γ d₁ (latticePt L z) Ke Kh (rung (G.top n) d₁ 0)).indicator 1 ω *
            ∑ I ∈ cubeCells z L (L - N) (by lia), viscousMeasure M ω none I *
              (cellFail F n I).indicator 1 ω)) ∂completedLaw M +
        (∑ j ∈ Finset.Ico 1 J, ∑ z ∈ (finite_cellIndex d L (-2)).toFinset,
          ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M).indicator 1 ω * coreWeight a G d₁ F n (latticePt L z) ω *
            (firstGood M γ d₁ (latticePt L z) (G.top n) Ke Kh j).indicator 1 ω *
              viscousMeasure M ω none (cube (latticePt L z) (rung (G.top n) d₁ j)) ∂completedLaw M +
        ∑ z ∈ (finite_cellIndex d L (-2)).toFinset, ∫⁻ ω, coreWeight a G d₁ F n (latticePt L z) ω *
          ((allBad M γ d₁ (latticePt L z) (G.top n) Ke Kh (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M) J).indicator 1 ω *
            viscousMeasure M ω none (cube 0 0)) ∂completedLaw M)) := by
  set E := topEvent (d := d) γ c₂ d₁ (d₁ + 4) G.r G.M
  have hE : MeasurableSet[completedSigma M] E :=
    ladderSigma_le M d₁ 0 _ _ (measurableSet_topEvent M γ c₂ (d₁ + 4) G.r G.M 0 le_rfl)
  have htop3 := ((eq_topScale_iff (d₁ := d₁) (C₀ := d₁ + 4) (r := G.r) (by lia) _).1 rfl).2.1
  let S (z : Fin d → ℤ) (ω : ℤ → ShellField d) : ℝ≥0∞ := ∑ I ∈ cubeCells z L (L - N) (by lia),
    viscousMeasure M ω none I * (cellFail F n I).indicator 1 ω
  let R (z : Fin d → ℤ) (ω : ℤ → ShellField d) : ℝ≥0∞ := E.indicator 1 ω *
    (coreWeight a G d₁ F n (latticePt L z) ω * {_ω | deepMask G d₁ n (latticePt L z)}.indicator 1 ω * S z ω)
  have hL2 : L ≤ -2 := by have := G.top_le n; lia
  have hLL : ∀ z ∈ (finite_cellIndex d L (-2)).toFinset, cube (latticePt L z) L ⊆ cube 0 0 := fun z hz ↦ by
    have h1 := (cube_cellPartition hL2 (0 : Vec d)).2.1 z ((Set.Finite.mem_toFinset _).1 hz)
    rw [zero_add] at h1
    exact h1.trans (TwoLevel.chainA_cube_subset 0 (by norm_num))
  have hSV (z : Fin d → ℤ) (ω : ℤ → ShellField d) : S z ω ≤ viscousMeasure M ω none (cube (latticePt L z) L) := by
    have h1 : viscousMeasure M ω none (cube (latticePt L z) L) =
        ∑ I ∈ cubeCells z L (L - N) (by lia), viscousMeasure M ω none I := by
      have h2 := setLIntegral_eq_sum_cells (viscousMeasure_absolutelyContinuous M ω)
        (show L - (N : ℤ) ≤ L by lia) (latticePt L z) fun _ ↦ 1
      simp only [setLIntegral_one] at h2
      rw [h2, Cells.sum_cubeCells]
    rw [h1]
    exact Finset.sum_le_sum fun I _ ↦ mul_le_of_le_one_right' (Set.indicator_le_self' (fun _ _ ↦ zero_le) ω)
  have hWm (z : Fin d → ℤ) := measurable_coreWeight_completed (a := a) (G := G) (d₁ := d₁) M hFm n (latticePt L z)
  have hcub (z : Fin d → ℤ) (hz : z ∈ (finite_cellIndex d L (-2)).toFinset) (j : ℕ) (hj : j < J) :
      cube (latticePt L z) (rung (G.top n) d₁ j) ⊆ cube 0 0 :=
    (TwoLevel.chainA_cube_subset _ (by lia)).trans (cube_subset_unit (latticePt_mem_of_mem hz)
      ((hJ j hj).trans htop3))
  have hRm (z) (hz : z ∈ (finite_cellIndex d L (-2)).toFinset) : Measurable[completedSigma M] (R z) := by
    refine (measurable_ind hE).mul (((hWm z).mul (measurable_ind ?_)).mul
      (Finset.measurable_fun_sum (m := completedSigma M) _ fun I hI ↦ ?_))
    · exact @MeasurableSet.const _ (completedSigma M) _
    · obtain ⟨y, rfl, hy⟩ := Cells.mem_cubeCells_iff_subset.1 hI
      refine (measurable_viscousMeasure M (measurableSet_cube _ _) (hy.trans (hLL z hz))).mul (measurable_ind ?_)
      have hNb : L - N ≤ G.buf n := by
        have h1 := G.top_succ_add_le hs1 n
        have h2 : G.top (n + 1) = G.top n - N := by rw [hN, BlockGrid.top, BlockGrid.top]; push_cast; ring
        lia
      rw [cellFail_eq hF hNb (Cells.latticePt_mem_cube (L - N) y)]
      exact hFm n _
  let X (z : Fin d → ℤ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
    ∑ j ∈ Finset.Ico 1 J, E.indicator 1 ω * coreWeight a G d₁ F n (latticePt L z) ω *
      (firstGood M γ d₁ (latticePt L z) (G.top n) Ke Kh j).indicator 1 ω *
        viscousMeasure M ω none (cube (latticePt L z) (rung (G.top n) d₁ j))
  let Y (z : Fin d → ℤ) (ω : ℤ → ShellField d) : ℝ≥0∞ := coreWeight a G d₁ F n (latticePt L z) ω *
    ((allBad M γ d₁ (latticePt L z) (G.top n) Ke Kh E J).indicator 1 ω * viscousMeasure M ω none (cube 0 0))
  have hXm (z) (hz : z ∈ (finite_cellIndex d L (-2)).toFinset) (j) (hj : j ∈ Finset.Ico 1 J) :
      Measurable[completedSigma M] fun ω ↦ E.indicator 1 ω * coreWeight a G d₁ F n (latticePt L z) ω *
      (firstGood M γ d₁ (latticePt L z) (G.top n) Ke Kh j).indicator 1 ω *
        viscousMeasure M ω none (cube (latticePt L z) (rung (G.top n) d₁ j)) := by
    refine (((measurable_ind hE).mul (hWm z)).mul (measurable_ind ?_)).mul
      (measurable_viscousMeasure M (measurableSet_cube _ _) (hcub z hz j (Finset.mem_Ico.1 hj).2))
    exact @MeasurableSet.inter _ (completedSigma M) _ _ (measurableSet_goodRung_completed M γ _ Ke Kh _)
      (measurableSet_forall_bad M γ _ _ Ke Kh j)
  have hYm (z) : Measurable[completedSigma M] (Y z) :=
    (hWm z).mul ((measurable_ind (@MeasurableSet.inter _ (completedSigma M) _ _ hE
      (measurableSet_forall_bad M γ _ _ Ke Kh J))).mul
        (measurable_viscousMeasure M (measurableSet_cube _ _) subset_rfl))
  have hsplit (z) (hz : z ∈ (finite_cellIndex d L (-2)).toFinset) : ∫⁻ ω, R z ω ∂completedLaw M ≤
      ∫⁻ ω, E.indicator 1 ω *
          (coreWeight a G d₁ F n (latticePt L z) ω * {_ω | deepMask G d₁ n (latticePt L z)}.indicator 1 ω *
            ((goodRung M γ d₁ (latticePt L z) Ke Kh (rung (G.top n) d₁ 0)).indicator 1 ω * S z ω)) ∂completedLaw M +
        (∑ j ∈ Finset.Ico 1 J, ∫⁻ ω, E.indicator 1 ω * coreWeight a G d₁ F n (latticePt L z) ω *
          (firstGood M γ d₁ (latticePt L z) (G.top n) Ke Kh j).indicator 1 ω *
            viscousMeasure M ω none (cube (latticePt L z) (rung (G.top n) d₁ j)) ∂completedLaw M +
          ∫⁻ ω, Y z ω ∂completedLaw M) := by
    rw [← lintegral_finsetSum _ (hXm z hz), ← lintegral_add_right _ (hYm z), ← lintegral_add_right]
    · refine lintegral_mono fun ω ↦ split_le M γ (latticePt L z) (G.top n) Ke Kh E J ω
        (Set.indicator_le_self' (fun _ _ ↦ zero_le) ω) (fun j ↦ (hSV z ω).trans (measure_mono
          (TwoLevel.chainA_cube_subset _ ?_))) ((hSV z ω).trans (measure_mono (hLL z hz)))
      have : (0 : ℤ) ≤ (d₁ + 4) * j := by positivity
      rw [rung]; lia
    · exact (Finset.measurable_fun_sum (m := completedSigma M) _ (hXm z hz)).add (hYm z)
  have hmain : ∫⁻ ω, E.indicator 1 ω * coreTrace M a G d₁ F (n + 1) ω ∂completedLaw M =
      ∫⁻ ω, E.indicator 1 ω * coreTrace M a G d₁ F n ω ∂completedLaw M +
        a * ∑ z ∈ (finite_cellIndex d L (-2)).toFinset, ∫⁻ ω, R z ω ∂completedLaw M := by
    have hm : Measurable[completedSigma M] fun ω ↦ E.indicator 1 ω * coreTrace M a G d₁ F n ω :=
      (measurable_ind hE).mul (measurable_coreTrace M hs hs1 hF hFm n)
    rw [← lintegral_finsetSum _ hRm, ← lintegral_const_mul' _ _ ha, ← lintegral_add_left hm]
    refine lintegral_congr fun ω ↦ ?_
    rw [coreTrace_succ M hs hs1 hF n hL hN, mul_add, mul_left_comm, Finset.mul_sum]
  rw [hmain]
  refine add_le_add_right (mul_le_mul_right ((Finset.sum_le_sum hsplit).trans_eq ?_) _) _
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm (s := Finset.Ico 1 J)]

end ScalarMultifractal.One.Diff.Core
