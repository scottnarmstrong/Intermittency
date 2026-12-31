module

public import AnomalousScaling.Root.Threshold.Copies
public import AnomalousScaling.FirstOrder.OneShell12.ConditionalNorm
import AnomalousScaling.SecondOrder.Slopes.Data
import Mathlib.MeasureTheory.Function.LpSeminorm.Trim

/-!
# Conditional moments and the completed copy law

Conditioning on the original lower shells after averaging the copies
is equivalent to conditioning on the pullback of that sigma-algebra
in the joint experiment.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ} {W : Type*} [mW : MeasurableSpace W]

private theorem os5_copy_trim (M : ABKModel d) (ρ : Measure W) :
    let m₀ : MeasurableSpace ((ℤ → ShellField d) × W) := inferInstance
    ∃ hm : m₀ ≤ copySigma M ρ, (copyLaw M ρ).trim hm = M.P.toMeasure.prod ρ := by
  intro m₀
  have hm : m₀ ≤ copySigma M ρ := fun _ hs ↦ MeasurableSet.nullMeasurableSet hs
  exact ⟨hm, Measure.ext fun s hs ↦ by
    rw [trim_measurableSet_eq _ hs]
    rfl⟩

/-- Raw measurable variables have the same moments under the completed copy law. -/
theorem oneShell_eLpNorm_copyLaw (M : ABKModel d) (ρ : Measure W)
    {f : (ℤ → ShellField d) × W → ℝ≥0∞} (hf : Measurable f) (q : ℝ≥0∞) :
    eLpNorm f q (copyLaw M ρ) = eLpNorm f q (M.P.toMeasure.prod ρ) := by
  obtain ⟨hm, he⟩ := os5_copy_trim M ρ
  rw [← he, eLpNorm_trim hm hf.stronglyMeasurable]

/-- Fubini for the conditional moment on the joint law, including its completion. -/
theorem oneShell_copy_condLExp (M : ABKModel d) (ρ : Measure W) [IsProbabilityMeasure ρ]
    (l : ℤ) {f : (ℤ → ShellField d) × W → ℝ≥0∞} (hf : Measurable f) :
    let G := sigmaLE M l Set.univ
    let H := fun ω ↦ ∫⁻ w, f (ω, w) ∂ρ
    @condLExp _ (copySigma M ρ) (MeasurableSpace.comap Prod.fst G) (copyLaw M ρ) f =ᵐ[copyLaw M ρ]
      fun z ↦ @condLExp _ (completedSigma M) G (completedLaw M) H z.1 := by
  dsimp only
  let Ω := (ℤ → ShellField d)
  let P := @ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P
  let H : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ w, f (ω, w) ∂ρ
  let π := (Prod.fst : Ω × W → Ω)
  have hfst : @MeasurePreserving _ _ (copySigma M ρ) (completedSigma M) π
      (copyLaw M ρ) (completedLaw M) :=
    measurePreserving_copyLaw M ρ (measurePreserving_fst (μ := P) (ν := ρ))
  have hG := sigmaLE_le_completedSigma M l Set.univ
  have hπ : @Measurable _ _ (copySigma M ρ) (completedSigma M) π := @MeasurePreserving.measurable _ _ (copySigma M ρ) (completedSigma M) _ _ _ hfst
  have hG' : MeasurableSpace.comap π (sigmaLE M l Set.univ) ≤ copySigma M ρ := by
    rintro _ ⟨B, hB, rfl⟩
    exact hπ (hG B hB)
  obtain ⟨hm, he⟩ := os5_copy_trim M ρ
  have hH : Measurable H := hf.lintegral_prod_right'
  refine (ae_eq_condLExp hG' (copyLaw M ρ) _
    ((measurable_condLExp (sigmaLE M l Set.univ) (completedLaw M) H).comp
      (comap_measurable π)) ?_).symm
  intro s hs
  obtain ⟨A, hA, rfl⟩ := hs
  have hAc : MeasurableSet[completedSigma M] A := hG A hA
  have hleft := @MeasurePreserving.setLIntegral_comp_preimage _ _ (copySigma M ρ)
    (completedSigma M) (copyLaw M ρ) (completedLaw M) π hfst A hAc _
    ((measurable_condLExp (sigmaLE M l Set.univ) (completedLaw M) H).mono hG le_rfl)
  rw [Function.comp_def, hleft, setLIntegral_condLExp hG (completedLaw M) H hA]
  have hAn : NullMeasurableSet A P := hAc
  obtain ⟨B, -, hB, hAB⟩ := hAn.exists_measurable_superset_ae_eq
  have hAB₁ : A =ᵐ[completedLaw M] B := ae_iff.2 (ae_iff.1 hAB.symm)
  have hq : @Measure.QuasiMeasurePreserving _ _ (completedSigma M) (copySigma M ρ) π
      (copyLaw M ρ) (completedLaw M) :=
    @MeasurePreserving.quasiMeasurePreserving _ _ (copySigma M ρ) (completedSigma M) _ _ _ hfst
  have hAB₂ : π ⁻¹' A =ᵐ[copyLaw M ρ] π ⁻¹' B :=
    @Measure.QuasiMeasurePreserving.ae _ _ (copySigma M ρ) (completedSigma M) _ _ _ hq _ hAB₁
  rw [setLIntegral_congr hAB₁, setLIntegral_congr hAB₂,
    ← lintegral_indicator (pi_le_completedSigma M B hB),
    AnomalousScaling.SecondOrder.so_lintegral_completedLaw M (hH.indicator hB).aemeasurable,
    lintegral_indicator hB]
  have hpB : MeasurableSet (π ⁻¹' B) := measurable_fst hB
  rw [← lintegral_indicator (hm _ hpB), ← lintegral_trim hm (hf.indicator hpB), he, lintegral_indicator hpB]
  have hs : π ⁻¹' B = B ×ˢ Set.univ := by ext z; simp [π]
  rw [hs, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hf.aemeasurable]

/-- A majorant on the original shell space remains valid after averaging
the independent copies before taking the conditional fourth moment. -/
theorem oneShell_copy_condNorm_le (M : ABKModel d) (ρ : Measure W) [IsProbabilityMeasure ρ]
    (l : ℤ) {f : (ℤ → ShellField d) × W → ℝ≥0∞} (hf : Measurable f)
    {Y : (ℤ → ShellField d) → ℝ≥0∞}
    (hY : @foCondNorm _ (copySigma M ρ) (MeasurableSpace.comap Prod.fst (sigmaLE M l Set.univ))
      (copyLaw M ρ) 4 f ≤ᵐ[copyLaw M ρ] fun z ↦ Y z.1) :
    @foCondNorm _ (completedSigma M) (sigmaLE M l Set.univ) (completedLaw M) 4
        (fun ω ↦ (∫⁻ w, f (ω, w) ^ (4 : ℝ) ∂ρ) ^ (1 / 4 : ℝ)) ≤ᵐ[completedLaw M] Y := by
  let Z := @foCondNorm _ (completedSigma M) (sigmaLE M l Set.univ) (completedLaw M) 4
    (fun ω ↦ (∫⁻ w, f (ω, w) ^ (4 : ℝ) ∂ρ) ^ (1 / 4 : ℝ))
  have he := oneShell_copy_condLExp M ρ l (hf.pow_const (4 : ℝ))
  have h : ∀ᵐ z ∂copyLaw M ρ, Z z.1 ≤ Y z.1 := by
    filter_upwards [hY, he] with z hYz hz
    have H := (congrArg (· ^ (1 / 4 : ℝ)) hz).symm.trans_le hYz
    simpa only [Z, foCondNorm, one_div, ENNReal.rpow_inv_rpow (by norm_num : (4 : ℝ) ≠ 0)] using H
  have hp : ∀ᵐ z ∂M.P.toMeasure.prod ρ, Z z.1 ≤ Y z.1 := ae_iff.2 (ae_iff.1 h)
  apply AnomalousScaling.SecondOrder.so_ae_completedLaw M
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with ω hω
  exact hω.exists.choose_spec

end AnomalousScaling.FirstOrder
