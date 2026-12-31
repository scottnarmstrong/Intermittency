module

public import AnomalousScaling.FirstOrder.OneShell5.Copy
public import AnomalousScaling.Root.Defs.Expansion
import Mathlib.MeasureTheory.Function.LpSeminorm.Trim

/-!
# Reduction from the two-copy space

The weighted reduction uses the product of the completed original law
and the first-copy law. Taking the fourth mean in the second copy gives
both terms on that product and preserves their ordinary fourth moments.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- The fourth mean over the second copy. -/
@[expose] noncomputable def oneShellSecondMean {Ω A B : Type*} [MeasurableSpace B] (ρ : Measure B)
    (f : Ω × A × B → ℝ≥0∞) (z : Ω × A) : ℝ≥0∞ :=
  (∫⁻ v, f (z.1, z.2, v) ^ (4 : ℝ) ∂ρ) ^ (1 / 4 : ℝ)

/-- The fourth mean over the second copy is measurable in the remaining
coordinates. -/
theorem measurable_oneShellSecondMean {Ω A B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B] (ρ : Measure B) [SFinite ρ]
    {f : Ω × A × B → ℝ≥0∞} (hf : Measurable f) :
    Measurable (oneShellSecondMean ρ f) := by
  let e := MeasurableEquiv.prodAssoc (α := Ω) (β := A) (γ := B)
  exact ((hf.comp e.measurable).pow_const (4 : ℝ)).lintegral_prod_right'.pow_const (1 / 4 : ℝ)

/-- The map forgetting the completion of the original sigma-algebra,
with the first copy retained. -/
private theorem os5_measurePreserving_completed_prod {d : ℕ} {A : Type*}
    [MeasurableSpace A] (M : ABKModel d) (ν : Measure A) [SFinite ν] :
    @MeasurePreserving ((ℤ → ShellField d) × A) ((ℤ → ShellField d) × A)
      ((completedSigma M).prod inferInstance) (MeasurableSpace.pi.prod inferInstance)
      id (@Measure.prod _ _ (completedSigma M) inferInstance (completedLaw M) ν) (M.P.toMeasure.prod ν) := by
  have hm := pi_le_completedSigma M
  have hf : @Measurable (ℤ → ShellField d) (ℤ → ShellField d) (completedSigma M) MeasurableSpace.pi id :=
    measurable_id'' hm
  have hmap : @Measure.map _ _ (completedSigma M) MeasurableSpace.pi id (completedLaw M) =
      M.P.toMeasure := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hf hs]
    rfl
  change @MeasurePreserving _ _ ((completedSigma M).prod inferInstance)
    (MeasurableSpace.pi.prod inferInstance) (Prod.map id id) _ _
  have hfid := @MeasurePreserving.mk _ _ (completedSigma M) MeasurableSpace.pi id
    (completedLaw M) (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P) hf hmap
  exact @MeasurePreserving.prod _ _ A (completedSigma M) MeasurableSpace.pi _ A _ _ _ _ _ _ _ _ _
    hfid (MeasurePreserving.id ν)

/-- Apply the second-copy Minkowski bound under the product law used by
the one-shell reduction. -/
theorem oneShell_second_mean_split {d : ℕ} {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (M : ABKModel d) (ν : Measure A) (ρ : Measure B) [SFinite ν] [IsProbabilityMeasure ρ]
    {D : (ℤ → ShellField d) × A → ℝ≥0∞} {c r : (ℤ → ShellField d) × A × B → ℝ≥0∞}
    (hc : Measurable c) (hr : Measurable r)
    (h : ∀ᵐ z ∂M.P.toMeasure.prod (ν.prod ρ), D (z.1, z.2.1) ≤ c z + r z) :
    D ≤ᵐ[@Measure.prod _ _ (completedSigma M) inferInstance (completedLaw M) ν] fun z ↦ oneShellSecondMean ρ c z + oneShellSecondMean ρ r z := by
  have hmp := os5_measurePreserving_completed_prod M ν
  have hq := @MeasurePreserving.quasiMeasurePreserving _ _ ((completedSigma M).prod inferInstance)
    (MeasurableSpace.pi.prod inferInstance) _ _ _ hmp
  exact @Measure.QuasiMeasurePreserving.ae _ _ ((completedSigma M).prod inferInstance)
    (MeasurableSpace.pi.prod inferInstance) _ _ _ hq _ (oneShell_second_copy_le hc hr h)

/-- The ordinary fourth moment after the second copy is integrated out. -/
theorem oneShell_second_mean_eLpNorm {d : ℕ} {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (M : ABKModel d) (ν : Measure A) (ρ : Measure B) [SFinite ν] [SFinite ρ]
    {f : (ℤ → ShellField d) × A × B → ℝ≥0∞} (hf : Measurable f) :
    @eLpNorm _ _ _ _ ((completedSigma M).prod inferInstance) (oneShellSecondMean ρ f) 4 (@Measure.prod _ _ (completedSigma M) inferInstance (completedLaw M) ν) =
      eLpNorm f 4 (M.P.toMeasure.prod (ν.prod ρ)) := by
  have hg := measurable_oneShellSecondMean ρ hf
  have he := eLpNorm_comp_measurePreserving (p := 4) hg.aestronglyMeasurable
    (os5_measurePreserving_completed_prod M ν)
  exact he.trans (oneShell_second_copy_eLpNorm hf)

/-- Iterating the single-copy and second-copy fourth means integrates both
copies, as in the centred bound of Steps 3 and 4. -/
theorem oneShell_second_mean_iterated {Ω A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (ν : Measure A) (ρ : Measure B) [SFinite ρ] {f : Ω × A × B → ℝ≥0∞}
    (ω : Ω) :
    (∫⁻ u, oneShellSecondMean ρ f (ω, u) ^ (4 : ℝ) ∂ν) ^ (1 / 4 : ℝ) =
      (∫⁻ u, ∫⁻ v, f (ω, u, v) ^ (4 : ℝ) ∂ρ ∂ν) ^ (1 / 4 : ℝ) := by
  simp only [oneShellSecondMean, one_div, ENNReal.rpow_inv_rpow (by norm_num : (4 : ℝ) ≠ 0)]

end AnomalousScaling.FirstOrder
