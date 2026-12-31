module

public import IntermittentField.Exponents.Joining.Copy.Shell

/-!
# Joining, Step 1: from the pointwise bound to the expectation (08:219–222)

If `F(ω) ≤ A 1_G(ω) S(ω) H(ω')` off a bad set `{ω ∉ G} ∪ Eᶜ` where `F ≤ B`, and `E[S | 𝒢] ≤ c` on `G`, then
`E F ≤ A c E H + B (P[Gᶜ] + μ[Eᶜ])` (`exjwin_expect`): `μ = exjLaw M l Q` is the law of `(ω, ω')`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.Root
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

theorem exjwin_expect (M : ABKModel d) (l : ℤ) (Q : Set (Vec d)) {G : Set (ℤ → ShellField d)}
    (hG : MeasurableSet[sigmaGT M l ⊔ sigmaLE M l Qᶜ] G) {c A B : ℝ≥0∞} (hA : A ≠ ∞)
    {S H F : (ℤ → ShellField d) → ℝ≥0∞} (hS : Measurable S) (hH : Measurable H)
    (hc : ∀ᵐ ω ∂completedLaw M, ω ∈ G →
      condLExp (sigmaGT M l ⊔ sigmaLE M l Qᶜ) (completedLaw M) S ω ≤ c)
    (T : Set ((ℤ → ShellField d) × (ℤ → ShellField d)))
    (hF : ∀ᵐ q ∂exjLaw M l Q, F q.1 ≤ A * (G.indicator S q.1 * H q.2) + T.indicator (fun _ ↦ B) q) :
    ∫⁻ ω, F ω ∂M.P.toMeasure ≤ A * (c * ∫⁻ ω, H ω ∂M.P.toMeasure) +
      B * exjLaw M l Q T := by
  obtain ⟨T', hTT', hT', hμT'⟩ := exists_measurable_superset (exjLaw M l Q) T
  calc ∫⁻ ω, F ω ∂M.P.toMeasure = ∫⁻ ω, F ω ∂(exjLaw M l Q).map Prod.fst := by rw [exjLaw_map_fst]
    _ ≤ ∫⁻ q, F q.1 ∂exjLaw M l Q := lintegral_map_le F measurable_fst.aemeasurable
    _ ≤ ∫⁻ q, (A * (G.indicator S q.1 * H q.2) + T'.indicator (fun _ ↦ B) q) ∂exjLaw M l Q := by
        refine lintegral_mono_ae (hF.mono fun q hq ↦ hq.trans ?_)
        exact add_le_add le_rfl (Set.indicator_le_indicator_of_subset hTT' (fun _ ↦ zero_le) q)
    _ = A * ∫⁻ q, G.indicator S q.1 * H q.2 ∂exjLaw M l Q + B * exjLaw M l Q T' := by
        rw [lintegral_add_right _ (measurable_const.indicator hT'), lintegral_const_mul' _ _ hA,
          lintegral_indicator_const hT']
    _ ≤ A * (c * ∫⁻ ω, H ω ∂M.P.toMeasure) + B * exjLaw M l Q T := by
        rw [hμT']
        exact add_le_add (mul_le_mul' le_rfl (exjLaw_cond_le M l Q hG hS hH hc)) le_rfl

end IntermittentField
