module

public import AnomalousScaling.FirstOrder.OneShell4.CopyLaw
public import AnomalousScaling.FirstOrder.OneShell4.Moment
import AnomalousScaling.Block.Block.Resample
import AnomalousScaling.Fresh.Shell.Displays
import AnomalousScaling.FirstOrder.OneShell12.ShellMaximum
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.MatrixNorms

/-!
# Copy sample and its upper-shell factor

Use the original configuration and two independent values at the resampled
index. The two resampled configurations agree with the original away from
that index. The fresh matrix can be taken in its finite-sum version.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02 (matrixOperatorNorm matrixOperatorNorm_nonneg vecNorm vecNorm_nonneg)
open AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- The three configurations on the sample with two values for the shell copies. -/
@[expose] def oneShellBandCopies {d : ℕ} (k : ℤ) (a : Fin 3 × ℤ)
    (p : (ℤ → ShellField d) × ShellField d × ShellField d) : ShellField d :=
  (![p.1, Function.update p.1 k p.2.1, Function.update p.1 k p.2.2] :
    Fin 3 → ℤ → ShellField d) a.1 a.2

/-- The finite sum used for measurability agrees with the fresh matrix on
configurations with good lower tails. -/
theorem oneShell_band_osaT_eq {d : ℕ} [NeZero d] (M : ABKModel d) {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
    {ω : ℤ → ShellField d} (hω : Cutoff.LowerTailGood ω) :
    osaT M i m ω = blockFresh M hs i ω := by
  have hm : m - ((m - L).toNat : ℤ) = L := by have := hs.2.2; omega
  rw [blockFresh, Fresh.freshMatrix_eq_sum_oneShellMatrix_of_lowerTailGood M hω,
    osaT, hm, Finset.smul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [AnomalousScaling.Block.blkShellTerm, hm]

/-- Every shell coordinate of the three configurations has its original marginal law. -/
theorem oneShell_band_copies_law {d : ℕ} (M : ABKModel d) (k : ℤ) :
    let P := M.P.toMeasure
    let ν := P.map fun ω : ℤ → ShellField d ↦ ω k
    let μ := P.prod (ν.prod ν)
    ∀ a : Fin 3 × ℤ, Measurable (oneShellBandCopies (d := d) k a) ∧
      μ.map (oneShellBandCopies k a) = P.map (fun ω : ℤ → ShellField d ↦ ω a.2) := by
  intro P ν μ a
  have hk : Measurable fun ω : ℤ → ShellField d ↦ ω k := measurable_pi_apply k
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hk.aemeasurable).2 inferInstance
  have hfst : μ.map Prod.fst = P := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : μ.map Prod.snd = ν.prod ν := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  have h₀ (l : ℤ) : μ.map (fun p ↦ p.1 l) = P.map (fun ω ↦ ω l) := by
    change μ.map ((fun ω : ℤ → ShellField d ↦ ω l) ∘ Prod.fst) = _
    rw [← Measure.map_map (measurable_pi_apply l) measurable_fst, hfst]
  let Ω := (ℤ → ShellField d) × ShellField d × ShellField d
  obtain ⟨b, l⟩ := a
  fin_cases b
  · exact ⟨(measurable_pi_apply l).comp measurable_fst, h₀ l⟩
  · change Measurable (fun p : Ω ↦ Function.update p.1 k p.2.1 l) ∧ _
    by_cases h : l = k
    · subst l
      change Measurable (fun p : Ω ↦ Function.update p.1 k p.2.1 k) ∧
        μ.map (fun p : Ω ↦ Function.update p.1 k p.2.1 k) = ν
      simp only [Function.update_self]
      refine ⟨measurable_snd.fst, ?_⟩
      change μ.map (Prod.fst ∘ Prod.snd) = ν
      rw [← Measure.map_map measurable_fst measurable_snd, hsnd, Measure.map_fst_prod,
        measure_univ, one_smul]
    · change Measurable (fun p : Ω ↦ Function.update p.1 k p.2.1 l) ∧
        μ.map (fun p : Ω ↦ Function.update p.1 k p.2.1 l) = P.map (fun ω ↦ ω l)
      simp only [Function.update_of_ne h]
      exact ⟨(measurable_pi_apply l).comp measurable_fst, h₀ l⟩
  · change Measurable (fun p : Ω ↦ Function.update p.1 k p.2.2 l) ∧ _
    by_cases h : l = k
    · subst l
      change Measurable (fun p : Ω ↦ Function.update p.1 k p.2.2 k) ∧
        μ.map (fun p : Ω ↦ Function.update p.1 k p.2.2 k) = ν
      simp only [Function.update_self]
      refine ⟨measurable_snd.snd, ?_⟩
      change μ.map (Prod.snd ∘ Prod.snd) = ν
      rw [← Measure.map_map measurable_snd measurable_snd, hsnd, Measure.map_snd_prod,
        measure_univ, one_smul]
    · change Measurable (fun p : Ω ↦ Function.update p.1 k p.2.2 l) ∧
        μ.map (fun p : Ω ↦ Function.update p.1 k p.2.2 l) = P.map (fun ω ↦ ω l)
      simp only [Function.update_of_ne h]
      exact ⟨(measurable_pi_apply l).comp measurable_fst, h₀ l⟩

/-- Each upper shell coordinate of the three configurations is measurable in
the original upper shells and the copy variables. -/
theorem oneShell_band_copies_upper {d : ℕ} {L' k : ℤ}
    (a : Fin 3 × ℤ) (ha : L' < a.2) :
    let Ω := (ℤ → ShellField d) × ShellField d × ShellField d
    let H := MeasurableSpace.comap (fun p : Ω ↦ ((fun l : Set.Ioi L' ↦ p.1 l), p.2)) inferInstance
    Measurable[H] (oneShellBandCopies (d := d) k a) := by
  intro Ω H
  let F := fun p : Ω ↦ ((fun l : Set.Ioi L' ↦ p.1 l), p.2)
  have hlo : Measurable[H] fun p : Ω ↦ p.1 a.2 :=
    ((measurable_pi_apply (⟨a.2, ha⟩ : Set.Ioi L')).comp measurable_fst).comp (comap_measurable F)
  obtain ⟨b, l⟩ := a
  fin_cases b
  · exact hlo
  · change Measurable[H] fun p : Ω ↦ Function.update p.1 k p.2.1 l
    by_cases h : l = k
    · subst l
      simp only [Function.update_self]
      have he : Measurable fun q : (Set.Ioi L' → ShellField d) × ShellField d × ShellField d ↦ q.2.1 :=
        measurable_snd.fst
      exact he.comp (comap_measurable F)
    · simpa only [Function.update_of_ne h] using hlo
  · change Measurable[H] fun p : Ω ↦ Function.update p.1 k p.2.2 l
    by_cases h : l = k
    · subst l
      simp only [Function.update_self]
      have he : Measurable fun q : (Set.Ioi L' → ShellField d) × ShellField d × ShellField d ↦ q.2.2 :=
        measurable_snd.snd
      exact he.comp (comap_measurable F)
    · simpa only [Function.update_of_ne h] using hlo

end AnomalousScaling.FirstOrder
