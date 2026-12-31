module

public import AnomalousScaling.TwoLevel.Defs.Admissible
public import AnomalousScaling.Root.Algebra.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Rate and degree bounds for the two-level drift

A degree bound (k) and rate bound one for the underlying expansion give
degree (16k) and rate sixteen for its sixteenth power.
-/

public section

open MeasureTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} [NeZero d]

/-- A dominated variable uses the same indices and norm bound as its
majorant, with the sixteenth-power caps checked on those indices. -/
theorem twoLevel_admissible_of_domination (M : ABKModel d)
    {CX δcnt ε₀ : ℝ} {h : ℕ} {T : Finset ℤ} {V : Window d} {cV : ℤ}
    {s₀ rs Ct p : ℝ} {k a D A : ℕ} (hD : 16 * k ≤ D) (hA : 16 * a ≤ A)
    {Y Z : (ℤ → ShellField d) → ℝ≥0∞}
    (hY : AEMeasurable Y M.P.toMeasure)
    {ι : Type} [Countable ι]
    (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι Z)
    (hE : ∀ i, (E.index i).Admissible k a)
    (hdom : ∀ᵐ ω ∂completedLaw M, Y ω ≤ Z ω) {B : ℝ≥0∞ → ℝ≥0∞}
    (hB : ∀ q, E.norm CX (radiusProfile Ct p M.gamma rs) q ≤ B q) :
    IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D A Y B := by
  let G : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι Y :=
    ⟨E.coeff, E.measurable_coeff, E.index, by
      filter_upwards [hdom, E.dominates] with ω hy he
      exact hy.trans he⟩
  have hG (i : ι) : (G.index i).Admissible k a := hE i
  refine ⟨hY, ι, inferInstance, G, fun i ↦ ?_, fun i ↦ ?_, hB⟩
  · obtain ⟨hd, ha, hr⟩ := hG i
    exact ⟨hd.trans (by omega), ha.trans (by omega), hr⟩
  · obtain ⟨hd, ha, hr⟩ := G.admissible_power hG 15 i
    exact ⟨hd.trans hD, ha.trans hA, hr⟩

end AnomalousScaling.TwoLevel

namespace AnomalousScaling.Root.Algebra.Expansion

/-- A variable dominated by the rate-one count has a one-term expansion
with constant coefficient and empty error list. -/
theorem exists_twoLevel_pure_count {Ω Atom : Type*} {m out : MeasurableSpace Ω}
    {μ : @Measure Ω m} [IsProbabilityMeasure μ]
    {countExp : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞} {Y : Ω → ℝ≥0∞}
    (hY : ∀ᵐ ω ∂μ, Y ω ≤ countExp ω) :
    ∃ E : Expansion (m := m) Unit μ out countExp error Y,
      (∀ j, (E.index j).Admissible 0 1) ∧
      ∀ CX profile (q : ℝ≥0∞), q ≠ 0 →
        E.norm CX profile q = 4 * ENNReal.ofReal (Real.exp CX) := by
  let E : Expansion (m := m) Unit μ out countExp error Y :=
    ⟨fun _ _ ↦ 1, fun _ ↦ measurable_const, fun _ ↦ ⟨1, []⟩,
      hY.mono fun ω hω ↦ by simpa [PureIndex.eval] using hω⟩
  refine ⟨E, fun _ ↦ ⟨le_rfl, le_rfl, fun _ hj ↦ (List.not_mem_nil hj).elim⟩, ?_⟩
  intro CX profile q hq
  have hn : eLpNorm (fun _ : Ω ↦ (1 : ℝ≥0∞)) q μ = 1 := by
    rw [eLpNorm_const _ hq (NeZero.ne μ)]
    simp only [enorm_eq_self, measure_univ, ENNReal.one_rpow, mul_one]
  simp [E, Expansion.norm, PureIndex.profile, hn]

end AnomalousScaling.Root.Algebra.Expansion
