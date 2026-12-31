module

public import IntermittentField.Exponents.Joining.Copy.Shell
import AnomalousScaling.Root.Defs.Measurability
import AnomalousScaling.Weighted.Tree.Child
import AnomalousScaling.Weighted.TreeBottom.CondHolder

/-!
# Conditional resampling for two windows

The two-window product in Step 4 is first conditioned on the complement of the first
replacement cube. On this larger σ-algebra the second window is measurable. The tower
property then returns to the σ-algebra used to draw the copy.
-/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.Moments

/-- A common σ-algebra weight stays attached to the original sample when bounding a
conditional expectation in the resampling law. -/
theorem qiwinB5_weighted_copy {d : ℕ} (M : ABKModel d) (l : ℤ) (Q : Set (Vec d))
    {A F K H : (ℤ → ShellField d) → ℝ≥0∞}
    (hA₀ : Measurable A) (hF : Measurable F) (hH : Measurable H) :
    let g := sigmaGT M l ⊔ sigmaLE M l Qᶜ
    Measurable[g] A → Measurable[g] K →
    (∀ᵐ ω ∂completedLaw M, condLExp g (completedLaw M) F ω ≤ K ω) →
    (∫⁻ q, (A q.1 * F q.1) * H q.2 ∂exjLaw M l Q) ≤
      ∫⁻ q, (A q.1 * K q.1) * H q.2 ∂exjLaw M l Q := by
  intro g hA hK h
  have hg : g ≤ completedSigma M :=
    sup_le (completion_le_completedSigma M (iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le))
      (sigmaLE_le_completedSigma M l Qᶜ)
  have hF' := ((hF.mono (pi_le_completedSigma M) le_rfl).aemeasurable
    (μ := completedLaw M))
  have hc : ∀ᵐ ω ∂completedLaw M, ω ∈ Set.univ →
      condLExp g (completedLaw M) (fun η ↦ A η * F η) ω ≤ A ω * K ω := by
    filter_upwards [wtCondLExp_mul_of_measurable hg hA hF', h] with ω he hb _
    rw [he]
    exact mul_le_mul' le_rfl hb
  simpa only [Set.indicator_univ, Pi.mul_apply] using
    exjLaw_cond_le_var M l Q MeasurableSet.univ (hA.mul hK) (hA₀.mul hF) hH hc

/-- Step 4 with two windows. The first conditional estimate is taken on the larger
σ-algebra, where the second window factor is measurable. The copy may have an arbitrary
measurable weight, and a weight measurable on the common σ-algebra stays on the first
coordinate. -/
theorem qiwinB5_two_window_copy {d : ℕ} (M : ABKModel d) (l : ℤ)
    (Q : Set (Vec d))
    {A F₁ F₂ K₁ K₂ H : (ℤ → ShellField d) → ℝ≥0∞}
    (hA₀ : Measurable A) (hF₁ : Measurable F₁) (hF₂ : Measurable F₂) (hH : Measurable H)
    {v : MeasurableSpace (ℤ → ShellField d)} :
    let g := sigmaGT M l ⊔ sigmaLE M l Qᶜ
    g ≤ v → v ≤ completedSigma M →
    Measurable[g] A → Measurable[g] K₁ → Measurable[g] K₂ → Measurable[v] F₂ →
    (∀ᵐ ω ∂completedLaw M, condLExp v (completedLaw M) F₁ ω ≤ K₁ ω) →
    (∀ᵐ ω ∂completedLaw M, condLExp g (completedLaw M) F₂ ω ≤ K₂ ω) →
    (∫⁻ q, (A q.1 * (F₁ q.1 * F₂ q.1)) * H q.2 ∂exjLaw M l Q) ≤
      ∫⁻ q, (A q.1 * (K₁ q.1 * K₂ q.1)) * H q.2 ∂exjLaw M l Q := by
  intro g hgv hv hA hK₁ hK₂ hF₂v h₁ h₂
  have hg := hgv.trans hv
  have hF₁m := ((hF₁.mono (pi_le_completedSigma M) le_rfl).aemeasurable
    (μ := completedLaw M))
  have hF₂m := ((hF₂.mono (pi_le_completedSigma M) le_rfl).aemeasurable
    (μ := completedLaw M))
  have hfirst : ∀ᵐ ω ∂completedLaw M,
      condLExp v (completedLaw M) (fun η ↦ F₁ η * F₂ η) ω ≤ K₁ ω * F₂ ω := by
    have h := wtCondLExp_mul_of_measurable hv hF₂v hF₁m
    simp_rw [mul_comm (F₂ _) (F₁ _)] at h
    filter_upwards [h, h₁] with ω he hb
    rw [he, mul_comm (K₁ ω)]
    exact mul_le_mul' le_rfl hb
  have ht := tree_condLExp_tower (μ := completedLaw M) hgv hv (fun η ↦ F₁ η * F₂ η)
  have hsecond : ∀ᵐ ω ∂completedLaw M,
      condLExp g (completedLaw M) (fun η ↦ F₁ η * F₂ η) ω ≤ K₁ ω * K₂ ω := by
    filter_upwards [ht, condLExp_mono (mΩ := g) hfirst,
      wtCondLExp_mul_of_measurable hg hK₁ hF₂m, h₂] with ω he hs hk hb
    rw [← he]
    exact hs.trans (hk.le.trans (mul_le_mul' le_rfl hb))
  exact qiwinB5_weighted_copy M l Q hA₀ (hF₁.mul hF₂) hH hA (hK₁.mul hK₂) hsecond

end QuenchedIntermittency.Moments
