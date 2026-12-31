module

public import SpontaneousStochasticity.Chain.LevelEvents
import Mathlib.MeasureTheory.Measure.Continuity
import Algsuperdiff.Section3.Provider.BadEvents.LambdaLocal

/-! # Avoidance within each level and the product across shell levels -/

public section

namespace SpontaneousStochasticity.Chain

open Homogenization MeasureTheory ProbabilityTheory
open Algsuperdiff.Section3
open SpontaneousStochasticity.CoarseObservables
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- All low-shell tests hold on the chain of length (N). -/
@[expose] noncomputable def chainLevelZeroGood (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (Creg a eps : ℝ) (e : Vec d) (N : ℕ) : Set (ShellSequence d) :=
  {w | ∀ j ∈ Finset.range N, w ∉ chainLevelZeroBad hP nu Creg a eps e j}

/-- All enlarged-cube tests at a positive level hold. -/
@[expose] noncomputable def chainLargeShellGood (gamma : ℝ) (a eps : ℝ)
    (e : Vec d) (N l : ℕ) : Set (ShellSequence d) :=
  {w | ∀ i ∈ Finset.range (⌈(N : ℝ) / (4 * (3 : ℝ) ^ l)⌉₊ + 1),
    w ∉ chainLargeShellBad gamma a eps e l i}

private theorem chain_avoidance_measurable {Ω : Type*} [MeasurableSpace Ω]
    (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (n : ℕ) :
    MeasurableSet {w | ∀ i ∈ Finset.range n, w ∉ F i} := by
  have he : {w | ∀ i ∈ Finset.range n, w ∉ F i} = ⋂ i ∈ Finset.range n, (F i)ᶜ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ : i ∈ Finset.range n => (hF i).compl

theorem measurableSet_chainLevelZeroGood_index (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (Creg a eps : ℝ) (e : Vec d) (N : ℕ) :
    MeasurableSet[Cutoff.shellIndexSigma (Set.Iic 0)]
      (chainLevelZeroGood hP nu Creg a eps e N) := by
  let : MeasurableSpace (ShellSequence d) := Cutoff.shellIndexSigma (Set.Iic 0)
  apply chain_avoidance_measurable
  intro i
  exact Cutoff.lowerShellLocalSigma_le_shellIndexSigma_Iic _ _ _
    (measurableSet_chainLevelZeroBad_local hP nu Creg a eps e i)

theorem measurableSet_chainLargeShellGood_index {I : Set ℤ} {l : ℕ} (hl : (l : ℤ) ∈ I)
    (a eps : ℝ) (e : Vec d) (N : ℕ) :
    MeasurableSet[Cutoff.shellIndexSigma I] (chainLargeShellGood gamma a eps e N l) := by
  let : MeasurableSpace (ShellSequence d) := Cutoff.shellIndexSigma I
  exact chain_avoidance_measurable _ (measurableSet_chainLargeShellBad_index hl a eps e) _

/-- Apply the local lemma with the integer degree bound furnished by the
real index radius. -/
theorem chain_avoidance_measure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (bad : ℕ → Set Ω) (hb : ∀ i, MeasurableSet (bad i))
    (R ω : ℝ) (hR : 1 ≤ 2 * R) (hω : 0 ≤ ω) (hsmall : ω ≤ 1 / (4 * (2 * R)))
    (hprob : ∀ i, μ.real (bad i) ≤ ω)
    (hind : ∀ i s, i ∉ s → Disjoint s (chainNeighbors R i) →
      IndepSet (bad i) {w | ∀ j ∈ s, w ∉ bad j} μ)
    (n : ℕ) : ENNReal.ofReal (Real.exp (-4 * ω * n)) ≤
      μ {w | ∀ i ∈ Finset.range n, w ∉ bad i} := by
  let L := ⌊2 * R⌋₊
  have hRp : 0 < R := by linarith only [hR]
  have hL : 0 < L := (Nat.le_floor_iff (by positivity)).mpr (by simpa only [Nat.cast_one] using hR)
  have hLs : (L : ℝ) ≤ 2 * R := Nat.floor_le (by positivity)
  have hprob' : ω ≤ 1 / (4 * L) :=
    hsmall.trans (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hLs (by norm_num)))
  obtain ⟨hb₁, hb₂⟩ := localLemma_avoidance μ bad hb (chainNeighbors R) L hL ω hω hprob'
    (chainNeighbors_card_le hRp) hprob hind (Finset.range n)
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr
  change _ ≤ μ.real _
  simpa only [Finset.card_range] using hb₂.trans hb₁

/-- The probability of avoidance on all levels is bounded below by the
infimum of the finite products of the level probabilities. -/
theorem chain_levels_measure (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (Creg a eps : ℝ) (e : Vec d) (N : ℕ) :
    let E₀ := chainLevelZeroGood hP nu Creg a eps e N
    let E := fun l : ℕ => chainLargeShellGood gamma a eps e N (l + 1)
    P.toMeasure (E₀ ∩ ⋂ l, E l) =
      ⨅ n : ℕ, P.toMeasure E₀ * ∏ l ∈ Finset.range n, P.toMeasure (E l) := by
  classical
  intro E₀ E
  let F (n : ℕ) := E₀ ∩ ⋂ l ∈ Finset.range n, E l
  let M := cutoffABKModel P hP nu
  have hFm (n : ℕ) : MeasurableSet[Cutoff.shellIndexSigma (Set.Iic (n : ℤ))] (F n) := by
    have hm₀ : MeasurableSet[Cutoff.shellIndexSigma (Set.Iic (n : ℤ))] E₀ := by
      let : MeasurableSpace (ShellSequence d) := Cutoff.shellIndexSigma (Set.Iic (n : ℤ))
      change MeasurableSet {w | ∀ j ∈ Finset.range N, w ∉ chainLevelZeroBad hP nu Creg a eps e j}
      apply chain_avoidance_measurable
      intro i
      have hσ : Cutoff.lowerShellLocalSigma 0
          (Algsuperdiff.Section5.Support.closedCubeAt (chainCenter e i) 0) ≤
          Cutoff.shellIndexSigma (Set.Iic (n : ℤ)) :=
        (Provider.BadEvents.lowerShellLocalSigma_mono (Int.natCast_nonneg n) Set.Subset.rfl).trans
          (Cutoff.lowerShellLocalSigma_le_shellIndexSigma_Iic _ _)
      exact hσ _ (measurableSet_chainLevelZeroBad_local hP nu Creg a eps e i)
    refine hm₀.inter (MeasurableSet.iInter fun l => MeasurableSet.iInter fun hl : l ∈ Finset.range n => ?_)
    have hl' : ((l + 1 : ℕ) : ℤ) ∈ Set.Iic (n : ℤ) := by
      change ((l + 1 : ℕ) : ℤ) ≤ n
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hl)
    exact measurableSet_chainLargeShellGood_index hl' a eps e N
  have hprod (n : ℕ) : P.toMeasure (F n) =
      P.toMeasure E₀ * ∏ l ∈ Finset.range n, P.toMeasure (E l) := by
    induction n with
    | zero => simp [F]
    | succ n ih =>
      have hd : Disjoint (Set.Iic (n : ℤ)) {((n + 1 : ℕ) : ℤ)} := by
        apply Set.disjoint_singleton_right.mpr
        change ¬ ((n + 1 : ℕ) : ℤ) ≤ n
        exact not_le.mpr (by exact_mod_cast Nat.lt_succ_self n)
      have hi := Cutoff.indep_shellIndexSigma_of_disjoint M hd
      have hEm := measurableSet_chainLargeShellGood_index
        (Set.mem_singleton (((n + 1 : ℕ) : ℤ))) a eps e N (gamma := gamma)
      have h := (hi.indepSet_of_measurableSet (hFm n) hEm).measure_inter_eq_mul
      have heq : F (n + 1) = F n ∩ E n := by
        ext w
        simp only [F, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range]
        constructor
        · rintro ⟨hz, hw⟩
          exact ⟨⟨hz, fun l hln => hw l (by omega)⟩, hw n (by omega)⟩
        · rintro ⟨⟨hz, hw⟩, hn⟩
          refine ⟨hz, fun l hl => ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hlt | rfl
          · exact hw _ hlt
          · exact hn
      rw [heq, Finset.prod_range_succ, ← mul_assoc, ← ih]
      exact h
  have hAnti : Antitone F := by
    intro m n hmn w hw
    simp only [F, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range] at hw ⊢
    exact ⟨hw.1, fun l hl => hw.2 l (hl.trans_le hmn)⟩
  have hInf : E₀ ∩ (⋂ l, E l) = ⋂ n, F n := by
    ext w
    simp only [F, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range]
    exact ⟨fun h n => ⟨h.1, fun l _ => h.2 l⟩, fun h =>
      ⟨(h 0).1, fun l => (h (l + 1)).2 l (by omega)⟩⟩
  rw [hInf, hAnti.measure_iInter (fun n =>
    (Cutoff.shellIndexSigma_le_borel _ _ (hFm n)).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
  simp only [hprod]

end SpontaneousStochasticity.Chain
