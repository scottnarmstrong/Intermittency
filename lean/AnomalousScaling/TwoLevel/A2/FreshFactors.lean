module

public import AnomalousScaling.Weighted.Leaf.DriftMoment
public import AnomalousScaling.Common.SubGaussian.Basic
public import AnomalousScaling.Frozen.Defs.sigmaIoc
import AnomalousScaling.Common.SubGaussian.Moments
import AnomalousScaling.TwoLevel.A1.FreshExpansion
import AnomalousScaling.Weighted.Defs.ShellSums

/-!
# Outside factors of the two-level majorants

The fresh fit and the discounted shell budget involve only shells above
the child scale, as in AZ 09:394 and 09:458.
-/

public section

open MeasureTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Weighted AnomalousScaling.SubGaussian
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

/-- The nonnegative fresh fit has the Gaussian moment bound in the
completed law. -/
theorem twoLevel_fresh_fit_moment {d : ℕ} (M : ABKModel d) (V : Window d)
    {L m : ℤ} (hV : V.scale ≤ L)
    {G : (ℤ → ShellField d) → ℝ} (hG : Measurable[sigmaIoc M L m] G) (hG₀ : ∀ ω, 0 ≤ G ω)
    {b q : ℝ} (hq : 1 ≤ q) (hψ : psi2Norm G M.P.toMeasure ≤ ENNReal.ofReal b) :
    eLpNorm (fun ω ↦ ENNReal.ofReal (G ω)) (ENNReal.ofReal q) (completedLaw M) ≤
      ENNReal.ofReal (2 * Real.sqrt q * b) := by
  have hm := hG.mono ((sigmaIoc_le_outsideSigma M V hV).trans (outsideSigma_le_completedSigma M V)) le_rfl
  have ha : AEMeasurable G M.P.toMeasure := NullMeasurable.aemeasurable hm
  rw [eLpNorm_completedLaw M ha.ennreal_ofReal]
  change eLpNorm (ENNReal.ofReal ∘ G) _ _ ≤ _
  rw [eLpNorm_ofReal _ (Filter.Eventually.of_forall hG₀),
    eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hq)).ne' ENNReal.ofReal_ne_top
      ha.aestronglyMeasurable, ENNReal.toReal_ofReal (zero_le_one.trans hq),
    ENNReal.ofReal_mul (by positivity)]
  exact (eLpNorm'_le_psi2Norm hq).trans (mul_le_mul_right hψ _)

/-- The coefficient of the band drift is measurable in the whole fresh
band and hence outside both the child and the terminal window. -/
theorem twoLevel_measurable_leafDriftCoeff_band {d : ℕ} (M : ABKModel d)
    (C Cδ γ cT cstar : ℝ) (h : ℕ) (V : Window d) (m : ℤ) :
    Measurable[sigmaIoc M V.scale m] (leafDriftCoeff C Cδ γ cT cstar h V m) := by
  let : MeasurableSpace (ℤ → ShellField d) := sigmaIoc M V.scale m
  unfold leafDriftCoeff
  refine ENNReal.measurable_ofReal.comp (((measurable_windowShellSum γ ?_).add_const _).const_mul _)
  intro k hk
  apply (measurable_windowShellSize γ k V).comp
  apply measurable_iff_comap_le.2
  unfold sigmaIoc completion
  exact (le_iSup₂ (f := fun l (_ : l ∈ Set.Ioc V.scale m) ↦
    MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω l) inferInstance) k
    (Finset.mem_Ioc.1 hk)).trans le_sup_left

end AnomalousScaling.TwoLevel
