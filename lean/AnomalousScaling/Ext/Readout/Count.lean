module

public import AnomalousScaling.Ext.Readout.Locality
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.Prelim.Count.Count

/-! # Finite and unrestricted cutoff tests in AZ §5.5 -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Readout

variable {d : ℕ} [NeZero d]

open Classical in
/-- On a finite interval all the bad scales of the unrestricted test are
already detected at one finite upper cutoff, possibly depending on the sample. -/
theorem eventually_count_finiteCutoff_eq (ν : ℝ) (σbar : ℤ → ℝ) (T : Finset ℤ)
    (R : Mat d) (ω : ℤ → ShellField d) (x : Vec d) (I : Finset ℤ) (ε : ℝ) :
    ∃ L₀ : ℤ, ∀ L ≥ L₀,
      I.filter (fun l ↦ ∃ m ∈ Finset.Icc l L, ε < pathError ν σbar T R ω x l m) =
        I.filter (fun l ↦ ∃ m ≥ l, ε < pathError ν σbar T R ω x l m) := by
  let bad := I.filter fun l ↦ ∃ m ≥ l, ε < pathError ν σbar T R ω x l m
  have hw (l : bad) : ∃ m ≥ l.1, ε < pathError ν σbar T R ω x l.1 m :=
    (Finset.mem_filter.1 l.2).2
  choose m hm he using hw
  obtain ⟨L₀, hL₀⟩ := (Set.finite_range m).bddAbove
  refine ⟨L₀, fun L hL ↦ Finset.ext fun l ↦ ?_⟩
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hl, m', hm', he'⟩
    exact ⟨hl, m', (Finset.mem_Icc.1 hm').1, he'⟩
  · rintro ⟨hl, hbad⟩
    let j : bad := ⟨l, Finset.mem_filter.2 ⟨hl, hbad⟩⟩
    exact ⟨hl, m j, Finset.mem_Icc.2 ⟨hm j, (hL₀ (Set.mem_range_self j)).trans hL⟩, he j⟩

open Classical in
/-- A capped count is measurable for the local shell σ-algebra of the testing
cubes through the cap. -/
theorem measurable_count_finiteCutoff (M : ABKModel d) (σbar : ℤ → ℝ)
    (hσ : ∀ l, 0 < σbar l) (T : Finset ℤ) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (I : Finset ℤ) (L : ℤ)
    (ε : ℝ) {U : Set (Vec d)} (hU : ∀ l ∈ I, closure (rotCube R (pathCentre T l x) l) ⊆ U) :
    Measurable[sigmaLE M L U] fun ω ↦
      (I.filter fun l ↦ ∃ m ∈ Finset.Icc l L, ε < pathError M.nu σbar T R ω x l m).card := by
  let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M L U
  simp only [Finset.card_filter]
  refine Finset.measurable_fun_sum _ fun l hl ↦ Measurable.ite ?_ measurable_const measurable_const
  have he : {ω : ℤ → ShellField d | ∃ m ∈ Finset.Icc l L, ε < pathError M.nu σbar T R ω x l m} =
      ⋃ m : Finset.Icc l L, {ω | ε < pathError M.nu σbar T R ω x l m} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, exists_prop]
  rw [he]
  refine MeasurableSet.iUnion fun m ↦ measurableSet_lt measurable_const ?_
  have hm := Finset.mem_Icc.1 m.2
  exact measurable_cutoff_centered_error M hR hR _ _ l l hm.2 (hm.1.trans hm.2)
    (hU l hl) (hU l hl) (by norm_num) (hσ l)

open Classical in
/-- The §5.5(a) density bound holds for every finite cap on the tested cutoffs,
with constants independent of the cap and the translated window. -/
theorem pre_count_finiteCutoff (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar ε : ℝ)
    (hcstar : 0 < cstar) (hε : ε ∈ Set.Ioc 0 (1 / 2)) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ (T : Finset ℤ) (R : Mat d), R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (a b L : ℤ), a ≤ b → ∀ ϑ ∈ Set.Icc (C * γ) 1,
        M.P.toMeasure {ω | ϑ * ((b : ℝ) - a + 1) <
          ((Finset.Icc a b).filter fun l ↦
            ∃ m ∈ Finset.Icc l L, ε < pathError M.nu (sigmaBar M) T R ω x l m).card} ≤
          ENNReal.ofReal (2 * Real.exp (-(ϑ * ((b : ℝ) - a + 1)) / (C * γ))) := by
  obtain ⟨C, γ₀, hC, hγ₀, h⟩ := pre_count d hd cstar ε hcstar hε
  refine ⟨C, γ₀, hC, hγ₀, fun γ M hM hrot hγ T R hR x a b L hab ϑ hϑ ↦ ?_⟩
  refine (measure_mono ?_).trans ((h γ M hM hrot hγ T R hR).1 x a b hab ϑ hϑ)
  intro ω hω
  have hi :
      ((Finset.Icc a b).filter fun l ↦
        ∃ m ∈ Finset.Icc l L, ε < pathError M.nu (sigmaBar M) T R ω x l m) ⊆
      ((Finset.Icc a b).filter fun l ↦
        ∃ m ≥ l, ε < pathError M.nu (sigmaBar M) T R ω x l m) := by
    intro l hl
    obtain ⟨hl, m, hm, he⟩ := Finset.mem_filter.1 hl
    exact Finset.mem_filter.2 ⟨hl, m, (Finset.mem_Icc.1 hm).1, he⟩
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact lt_of_lt_of_le hω (Nat.cast_le.mpr (Finset.card_le_card hi))

end AnomalousScaling.Readout
