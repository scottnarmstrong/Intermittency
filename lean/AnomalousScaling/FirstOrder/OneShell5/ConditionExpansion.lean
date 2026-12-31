module

public import AnomalousScaling.Root.Threshold.CopiesConditional
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.FirstOrder.OneShell12.ConditionalNorm

/-!
# Conditional majorants on the original shell space

After applying the root conditioning lemma on the space with copies, each
coefficient is measurable through the first projection. Factor the coefficients
through that projection to use the weighted moment theorem on the original law.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- Descend the conditional root majorant of AZ 13:423 and 13:425 to
the original shell space. -/
theorem exists_oneShell_conditional_majorant {d : ℕ} [NeZero d] {W : Type*}
    [MeasurableSpace W] (M : ABKModel d) (ρ : Measure W) [IsProbabilityMeasure ρ]
    (CX δcnt ε₀ : ℝ) (h : ℕ) (T : Finset ℤ) (V : Window d)
    {cV : ℤ} (hcV : V.scale ≤ cV) (s₀ rs : ℝ)
    {ι : Type*} [Countable ι] {X : (ℤ → ShellField d) × W → ℝ≥0∞}
    (E : CopyExpansion M ρ M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι X)
    {r : ℝ} (hr : 1 ≤ r) (profile : ℕ → ℝ≥0∞) :
    ∃ (Y : (ℤ → ShellField d) → ℝ≥0∞)
      (F : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι Y),
      F.index = E.index ∧
      (@foCondNorm _ (copySigma M ρ) (MeasurableSpace.comap Prod.fst (sigmaLE M cV Set.univ))
        (copyLaw M ρ) r X ≤ᵐ[copyLaw M ρ] fun z ↦ Y z.1) ∧
      ∀ q : ℝ, 1 ≤ q →
        F.norm CX profile (ENNReal.ofReal q) ≤ E.norm CX profile (ENNReal.ofReal (max q r)) := by
  obtain ⟨G, hG, -, hnorm⟩ :=
    exists_conditionalCopies M M.nu_pos M.gamma (fun l ↦ (Annealed.sigmaBar M l).2)
      CX δcnt ε₀ h T V hcV s₀ rs ρ E hr profile
  have hfac (j : ι) : ∃ f : (ℤ → ShellField d) → ℝ≥0∞,
      Measurable[outsideSigma M V] f ∧ G.coeff j = f ∘ Prod.fst := by
    let := outsideSigma M V
    exact (G.measurable_coeff j).exists_eq_measurable_comp
  choose f hf he using hfac
  let Y (ω : ℤ → ShellField d) : ℝ≥0∞ := ∑' j, f j ω *
    (G.index j).eval (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V cV)
      (rootError M.nu M.gamma (sigmaBar M) V cV s₀ rs) ω
  let F : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι Y :=
    ⟨f, hf, G.index, ae_of_all _ fun _ ↦ le_rfl⟩
  refine ⟨Y, F, hG, ?_, ?_⟩
  · exact G.dominates.mono fun z hz ↦ hz.trans_eq (tsum_congr fun j ↦ by
      rw [he j]; rfl)
  · intro q hq
    have hfst := measurePreserving_copyLaw M ρ
      (measurePreserving_fst (μ := M.P.toMeasure) (ν := ρ))
    refine le_trans ?_ (hnorm q hq)
    unfold Expansion.norm
    refine le_of_eq (tsum_congr fun j ↦ congrArg (fun z ↦ (G.index j).profile CX profile * z) ?_)
    rw [he j, eLpNorm_comp_measurePreserving
      ((hf j).mono (outsideSigma_le_completedSigma M V) le_rfl).aestronglyMeasurable hfst]

end AnomalousScaling.FirstOrder
