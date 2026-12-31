module

public import AnomalousScaling.SecondOrder.Chain1.Weight
public import AnomalousScaling.FirstOrder.OneShell12.ConditionalNorm
import AnomalousScaling.SecondOrder.Slopes.Conditional
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.Prelim.Shared.ShellSigma

/-! # The fresh weight in the relative remainder moment

An upper-shell moment controls its conditional norm on the lower shells by
independence. This also applies to the upper-shell majorant of the lagged factor.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.SecondOrder AnomalousScaling.FirstOrder
open scoped ENNReal

namespace AnomalousScaling.Step

/-- On conditioning below the block, the fresh weight has the same power mean
as under the environment law. A bound on its moment bounds that power mean. -/
theorem step_upper_shell_condNorm_le {d : ℕ} (M : ABKModel d) {L' m : ℤ}
    {X : (ℤ → ShellField d) → ℝ≥0∞} (hX : Measurable[sigmaIoc M L' m] X)
    {t : ℝ} (ht : 1 ≤ t) {C : ℝ≥0∞} (hC : 1 ≤ C)
    (hXt : ∫⁻ ω, X ω ^ t ∂completedLaw M ≤ C) :
    @foCondNorm _ (completedSigma M) (sigmaLE M L' Set.univ) (completedLaw M) t X
      ≤ᵐ[completedLaw M] fun _ ↦ C := by
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  have hm := hX.mono (completion_le_completedSigma M (shellsSigma_le_pi (Set.Ioc L' m))) le_rfl
  have hi := so_indep_sigmaIoc M L' m hX.comap_le
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  filter_upwards [so_condNorm_indep (sigmaLE_le_completedSigma M _ _) hm hi ht0] with ω hω
  rw [hω, so_eLpNorm_ofReal hm.aemeasurable ht0]
  exact (ENNReal.rpow_le_rpow hXt (by positivity)).trans
    ((ENNReal.rpow_le_rpow_of_exponent_le hC (one_div_le_one_div_of_le one_pos ht)).trans_eq
      (by rw [div_one, ENNReal.rpow_one]))

end AnomalousScaling.Step
