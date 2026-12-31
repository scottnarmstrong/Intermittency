module

public import SpontaneousStochasticity.Perturb.Grid
public import SpontaneousStochasticity.Depth.Regularity
import SpontaneousStochasticity.Depth.Measurable
import Mathlib.Data.ENat.Lattice

/-! # The common depth on the perturbation grids -/

public section

namespace SpontaneousStochasticity.Perturb

open Homogenization MeasureTheory Set CutoffRegularity
open Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section4.Support (triadicLatticePoint)

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The linear depth allowance, chosen to offset the growth in the grid count. -/
@[expose] noncomputable def perturbDepthSlope (d : ℕ) (Creg : ℝ) : ℕ :=
  ⌈((d : ℝ) + 1) * Real.log 3 / Creg⌉₊

/-- The supremum of the positive excesses of the local depths.
Truncated subtraction retains infinite depths and gives zero for an excess
whose allowance is larger than its depth. -/
@[expose] noncomputable def perturbDepth (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (Creg : ℝ) (m : ℤ) (ω : ShellSequence d) : ℕ∞ :=
  ⨆ l : ℕ, ⨆ v : {v // v ∈ perturbGrid d m l},
    localCutoffDepth hP nu (1 - Creg * Real.sqrt gamma) Creg (m - (l : ℤ)) m
      (triadicLatticePoint (m - (l : ℤ) - 2) v.1) ω -
      ((perturbDepthSlope d Creg * l : ℕ) : ℕ∞)

/-- The ceiling ensures that the tail cost offsets one extra factor of
three per mesh refinement, beyond the dimension-dependent count. -/
theorem perturbDepthSlope_mul_ge {Creg : ℝ} (hC : 0 < Creg) :
    ((d : ℝ) + 1) * Real.log 3 ≤ Creg * (perturbDepthSlope d Creg : ℝ) := by
  rw [mul_comm Creg, ← div_le_iff₀ hC]
  exact Nat.le_ceil _

/-- Each local depth is bounded by the aggregate depth plus its allowance. -/
theorem localCutoffDepth_le_perturbDepth (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (Creg : ℝ) (m : ℤ) (ω : ShellSequence d)
    {l : ℕ} {v : Fin d → ℤ} (hv : v ∈ perturbGrid d m l) :
    localCutoffDepth hP nu (1 - Creg * Real.sqrt gamma) Creg (m - (l : ℤ)) m
      (triadicLatticePoint (m - (l : ℤ) - 2) v) ω ≤
      perturbDepth hP nu Creg m ω + ((perturbDepthSlope d Creg * l : ℕ) : ℕ∞) := by
  apply tsub_le_iff_right.mp
  exact le_iSup_of_le l (le_iSup_of_le ⟨v, hv⟩ le_rfl)

/-- The aggregate depth only observes lower shells inside the larger cube. -/
theorem measurable_perturbDepth [NeZero d] (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) {Creg : ℝ} (hC : 0 ≤ Creg)
    (hα : 0 < 1 - Creg * Real.sqrt gamma) (m : ℤ) :
    @Measurable (ShellSequence d) ℕ∞ (Shell.lowerSigma m (openCube 0 (3 ^ (m + 3)))) _
      (perturbDepth hP nu Creg m) := by
  let : MeasurableSpace (ShellSequence d) := Shell.lowerSigma m (openCube 0 (3 ^ (m + 3)))
  let Y := perturbDepth hP nu Creg m
  have hsub (n : ℕ) : MeasurableSet {ω | Y ω ≤ (n : ℕ∞)} := by
    have he : {ω | Y ω ≤ (n : ℕ∞)} =
        ⋂ l : ℕ, ⋂ v : {v // v ∈ perturbGrid d m l}, {ω |
          localCutoffDepth hP nu (1 - Creg * Real.sqrt gamma) Creg (m - (l : ℤ)) m
            (triadicLatticePoint (m - (l : ℤ) - 2) v.1) ω ≤
            (n : ℕ∞) + ((perturbDepthSlope d Creg * l : ℕ) : ℕ∞)} := by
      ext ω
      simp only [Y, perturbDepth, mem_ofPred_eq, mem_iInter, iSup_le_iff, tsub_le_iff_right]
    rw [he]
    refine MeasurableSet.iInter fun l => MeasurableSet.iInter fun v => ?_
    have hm := Depth.measurable_localCutoffDepth hP nu hα
      (sub_le_self 1 (mul_nonneg hC (Real.sqrt_nonneg _))) hC (m - (l : ℤ)) m
      (triadicLatticePoint (m - (l : ℤ) - 2) v.1)
    exact (hm.mono (Shell.restrictionSigma_mono Subset.rfl (perturbGrid_cube_subset v.2)) le_rfl)
      (Set.to_countable (Iic ((n : ℕ∞) +
        ((perturbDepthSlope d Creg * l : ℕ) : ℕ∞)))).measurableSet
  apply ENat.measurable_iff.mpr
  intro n
  cases n with
  | zero =>
    exact (hsub 0).congr (by
      ext ω
      change Y ω ≤ (0 : ℕ∞) ↔ Y ω = (0 : ℕ∞)
      exact le_zero_iff)
  | succ n =>
    refine ((hsub (n + 1)).diff (hsub n)).congr ?_
    ext ω
    change Y ω ≤ ((n + 1 : ℕ) : ℕ∞) ∧ ¬ Y ω ≤ (n : ℕ∞) ↔
      Y ω = ((n + 1 : ℕ) : ℕ∞)
    generalize Y ω = a
    induction a using ENat.recTopCoe with
    | top => simp only [top_le_iff, ENat.natCast_ne_top, ENat.top_ne_natCast, false_and]
    | coe a =>
      simp only [Nat.cast_le, Nat.cast_inj]
      omega

/-- At each positive threshold, the aggregate tail event is exactly the
union of the local tails shifted by their linear allowances. -/
theorem perturbDepth_tail_event_succ (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (Creg : ℝ) (m : ℤ) (n : ℕ) :
    {ω | ((n + 1 : ℕ) : ℕ∞) ≤ perturbDepth hP nu Creg m ω} =
      ⋃ l : ℕ, ⋃ v : {v // v ∈ perturbGrid d m l}, {ω |
        ((n + 1 + perturbDepthSlope d Creg * l : ℕ) : ℕ∞) ≤
          localCutoffDepth hP nu (1 - Creg * Real.sqrt gamma) Creg (m - (l : ℤ)) m
            (triadicLatticePoint (m - (l : ℤ) - 2) v.1) ω} := by
  have hs (a : ℕ∞) (b : ℕ) :
      ((b + 1 : ℕ) : ℕ∞) ≤ a ↔ ¬ a ≤ (b : ℕ∞) := by
    induction a using ENat.recTopCoe with
    | top => simp
    | coe a =>
      simp only [Nat.cast_le]
      omega
  ext ω
  simp only [mem_ofPred_eq, mem_iUnion]
  rw [hs]
  simp only [perturbDepth, iSup_le_iff, tsub_le_iff_right, not_forall,
    ← Nat.cast_add]
  simp only [← hs, add_right_comm n, Nat.add_assoc]

end SpontaneousStochasticity.Perturb
