module

public import ScalarMultifractal.WeightedRecursion.Defs
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import IntermittentField.Dissipation.Moments.Osc.Weights
import ScalarMultifractal.ExceptionalLeaves.Pigeonhole
import ScalarMultifractal.ExceptionalLeaves.Shifts
import ScalarMultifractal.ExceptionalLeaves.Tests
import ScalarMultifractal.ExceptionalLeaves.UpperShells

/-! # The probability that a leaf is exceptional (Lemma 5.6)

Source: `sections/05-dimension.tex:236, 264`. The event that a leaf is exceptional is measurable up
to a null set. By the pigeonhole argument it is contained in the union of four events, one for each
condition, whose probabilities are bounded through the failures for one shift. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open ScalarMultifractal.Dimension.Local ScalarMultifractal.WeightedRecursion
open scoped ENNReal

namespace ScalarMultifractal.ExceptionalLeaves

variable {d : ℕ}

open Classical in
private theorem aemeasurable_card {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Finset ℕ)
    {A : ℕ → Set Ω} (hA : ∀ i ∈ s, NullMeasurableSet (A i) μ) :
    AEMeasurable (fun ω ↦ ((s.filter fun i ↦ ω ∈ A i).card : ℝ)) μ := by
  have h (ω : Ω) : ((s.filter fun i ↦ ω ∈ A i).card : ℝ) =
      ∑ i ∈ s, (A i).indicator (fun _ ↦ (1 : ℝ)) ω := by
    simp only [Set.indicator_apply, Finset.sum_boole]
  simp only [h]
  exact Finset.aemeasurable_fun_sum s fun i hi ↦ aemeasurable_const.indicator₀ (hA i hi)

/-- The condition (T1) is measurable. -/
theorem measurableSet_hasSmallErrors (M : ABKModel d) (ε₂ : ℝ) (b : ℕ) (l : ℤ) (v : Fin d → ℤ) :
    MeasurableSet {ω | HasSmallErrors M ε₂ b l v ω} := by
  classical
  simp only [HasSmallErrors, Set.ofPred_forall]
  refine Finset.measurableSet_biInter _ fun r _ ↦ MeasurableSet.iInter fun m ↦
    MeasurableSet.iInter fun hm ↦ ?_
  have h := osc_measurable_badCount M (latticePt l v) m r r hm ε₂
  convert h (measurableSet_singleton 0) using 1
  ext ω
  simp [Finset.filter_singleton, apply_ite Finset.card]

/-- **The event that a leaf is good** is measurable up to a null set. -/
theorem nullMeasurableSet_isGoodLeaf (M : ABKModel d) (γ q Λ ε₂ δ : ℝ) (b Mdep : ℕ) {n0 : ℤ}
    (hn0 : 0 ≤ n0) (z : Fin d → ℤ) (K : ℕ) (x : Vec d) :
    NullMeasurableSet {ω | IsGoodLeaf M γ q Λ ε₂ δ b Mdep n0 z K x ω} M.P.toMeasure := by
  classical
  have hcell (ι j : ℕ) (v : Fin d → ℤ) :
      NullMeasurableSet {ω | IsGood M γ q Λ ε₂ b Mdep n0 z ι j v ω} M.P.toMeasure := by
    have hl : innerScale n0 b (Mdep + b + 2) ι j + 2 ≤ 0 := by
      have := outerScale_le n0 (Mdep + b + 2) ι j
      simp only [innerScale]
      lia
    exact (NullMeasurableSet.const _).inter
      ((measurableSet_hasSmallErrors M ε₂ b _ v).nullMeasurableSet.inter
        ((nullMeasurableSet_le (aemeasurable_upperShellSize M γ _ hl) aemeasurable_const).inter
          (measurableSet_hasSmallBottom M q Λ Mdep _ v).nullMeasurableSet))
  refine nullMeasurableSet_le aemeasurable_const (aemeasurable_card _ fun ι _ ↦ ?_)
  exact nullMeasurableSet_le aemeasurable_const (aemeasurable_card _ fun j _ ↦ hcell ι j _)

open Classical in
/-- **One leaf.** If the failures of (ii) for all the shifts, and those of (iii) and of (iv) for each
shift, are bounded in probability by `a`, then the leaf with centre `x` is exceptional with
probability at most `17a` if the condition (i) fails for few shifts. -/
theorem measure_not_isGoodLeaf_le (M : ABKModel d) {γ q Λ ε₂ δ a : ℝ} (ha : 0 ≤ a) {b Mdep : ℕ}
    {n0 : ℤ} {z : Fin d → ℤ} {K : ℕ} (hK : 2 ≤ K) (hδ : 0 ≤ δ) (x : Vec d)
    (herr : M.P.toMeasure {ω | ((Mdep + b + 2 : ℕ) : ℝ) * (δ * ((K - 2 : ℕ) : ℝ) / 4) / 8 ≤
      ((Finset.Icc (-(n0 + K * (Mdep + b + 2 : ℕ)) + 1 - 2) (-n0 - 2 - b)).filter fun l ↦
        ¬ HasSmallErrors M ε₂ b l (cellOf l x) ω).card} ≤ ENNReal.ofReal a)
    (hsh : ∀ ι < Mdep + b + 2, M.P.toMeasure {ω | δ * ((K - 2 : ℕ) : ℝ) / 4 <
      ((Finset.Icc 1 (K - 2)).filter fun j ↦
        ¬ HasSmallUpperShells γ (innerScale n0 b (Mdep + b + 2) ι j)
          (cellOf (innerScale n0 b (Mdep + b + 2) ι j) x) ω).card} ≤ ENNReal.ofReal a)
    (hbot : ∀ ι < Mdep + b + 2, M.P.toMeasure {ω | δ * ((K - 2 : ℕ) : ℝ) / 4 <
      ((Finset.Icc 1 (K - 2)).filter fun j ↦
        ¬ HasSmallBottom M q Λ Mdep (innerScale n0 b (Mdep + b + 2) ι j)
          (cellOf (innerScale n0 b (Mdep + b + 2) ι j) x) ω).card} ≤ ENNReal.ofReal a) :
    M.P.toMeasure {ω | ¬ IsGoodLeaf M γ q Λ ε₂ δ b Mdep n0 z K x ω} ≤
      ENNReal.ofReal ((if ((Mdep + b + 2 : ℕ) : ℝ) < 8 * ((Finset.range (Mdep + b + 2)).filter
        fun ι ↦ δ * ((K - 2 : ℕ) : ℝ) / 4 < ((Finset.Icc 1 (K - 2)).filter fun j ↦
          ¬ IsInterior n0 z b (Mdep + b + 2) ι j
            (cellOf (innerScale n0 b (Mdep + b + 2) ι j) x)).card).card then 1 else 0) + 17 * a) := by
  set Mb := Mdep + b + 2 with hMb
  set R := δ * ((K - 2 : ℕ) : ℝ) / 4
  have hR : 0 ≤ R := by positivity
  set I := Finset.Icc 1 (K - 2) with hI
  have hIc : I.card = K - 2 := by rw [hI, Nat.card_Icc, Nat.add_sub_cancel]
  have hKc : ((K : ℝ) - 2) = I.card := by rw [hIc, Nat.cast_sub hK, Nat.cast_ofNat]
  set B : Prop := (Mb : ℝ) < 8 * ((Finset.range Mb).filter fun ι ↦ R < (I.filter fun j ↦
    ¬ IsInterior n0 z b Mb ι j (cellOf (innerScale n0 b Mb ι j) x)).card).card
  split_ifs with hB
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith only [ha])
  have h3 := measure_many_le (μ := M.P.toMeasure) (m := Mb) (by lia) _ hsh
  have h4 := measure_many_le (μ := M.P.toMeasure) (m := Mb) (by lia) _ hbot
  refine (measure_mono fun ω hω ↦ ?_).trans ((measure_union_le _ _).trans
    ((add_le_add herr ((measure_union_le _ _).trans (add_le_add h3 h4))).trans_eq ?_))
  · let C (c : Fin 4) (ι j : ℕ) : Prop := ![
      IsInterior n0 z b Mb ι j (cellOf (innerScale n0 b Mb ι j) x),
      HasSmallErrors M ε₂ b (innerScale n0 b Mb ι j) (cellOf (innerScale n0 b Mb ι j) x) ω,
      HasSmallUpperShells γ (innerScale n0 b Mb ι j) (cellOf (innerScale n0 b Mb ι j) x) ω,
      HasSmallBottom M q Λ Mdep (innerScale n0 b Mb ι j) (cellOf (innerScale n0 b Mb ι j) x) ω] c
    rw [Set.mem_ofPred_eq, IsGoodLeaf, not_le] at hω
    simp only [IsGoodForShift, goodCount, hKc] at hω
    obtain ⟨c, hc⟩ := exists_many_failures (C := C) (fun ι j h ↦ ⟨h 0, h 1, h 2, h 3⟩) hω
    rw [hIc] at hc
    fin_cases c
    · exact absurd hc hB
    · exact Or.inl (errors_card_le n0 (by lia) hR
        (fun l ↦ HasSmallErrors M ε₂ b l (cellOf l x) ω) hc)
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr hc)
  · rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add ha (by positivity)]
    congr 1
    ring

end ScalarMultifractal.ExceptionalLeaves
