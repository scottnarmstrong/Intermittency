module

public import IntermittentField.Genealogy.Split.Basic
public import MatrixChaos.Frozen.Defs.brownianSL
import IntermittentField.Genealogy.Split.Propagate

/-! # Two copies of the trunk identity (`06:70`, `06:92`)

If `(π₀ ⊗ P₀) ∘ (A, ω) ↦ A · X ω = π`, then the iterated integral over `π₀ ⊗ π₀` and two copies of `P₀` is the
integral against `π ⊗ π` (the right-hand side of `gnsplit_propagate`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter MatrixChaos
open scoped BoundedContinuousFunction NNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d k : ℕ}

/-- The pair-copy identity, for a measurable trunk variable. -/
private theorem gnsplit_pair_law_aux {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {π₀ π : Measure (Fin k → Mat d)} [IsProbabilityMeasure π₀] {X : Ω₀ → Mat d}
    (hX : Measurable X) (h : (π₀.prod P₀).map (fun p i ↦ p.1 i * X p.2) = π)
    (g : ((Fin k → Mat d) × (Fin k → Mat d)) →ᵇ ℝ) :
    ∫ A, ∫ ω₀, ∫ ω₀', g ((fun j ↦ A.1 j * X ω₀), (fun j ↦ A.2 j * X ω₀')) ∂P₀ ∂P₀ ∂π₀.prod π₀ =
      ∫ z, g z ∂π.prod π := by
  have : SecondCountableTopology (Mat d) := inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  set ψ : (Fin k → Mat d) × Ω₀ → (Fin k → Mat d) := fun p i ↦ p.1 i * X p.2 with hψ
  have hψm : Measurable ψ := measurable_pi_iff.2 fun i ↦ by
    show Measurable fun p : (Fin k → Mat d) × Ω₀ ↦ p.1 i * X p.2
    have h1 : Measurable fun p : (Fin k → Mat d) × Ω₀ ↦ (p.1 i, X p.2) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk (hX.comp measurable_snd)
    exact (continuous_mul (M := Mat d)).measurable.comp h1
  set Φ : ((Fin k → Mat d) × (Fin k → Mat d)) × (Ω₀ × Ω₀) → (Fin k → Mat d) × (Fin k → Mat d) :=
    fun θ ↦ (ψ (θ.1.1, θ.2.1), ψ (θ.1.2, θ.2.2)) with hΦ
  have hΦm : Measurable Φ := (hψm.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
    (hψm.comp (measurable_fst.snd.prodMk measurable_snd.snd))
  have hsec : ∀ s : Set (Fin k → Mat d), MeasurableSet s →
      (π₀.prod P₀).map ψ s = ∫⁻ A, P₀ {ω | ψ (A, ω) ∈ s} ∂π₀ := fun s hs ↦ by
    rw [Measure.map_apply hψm hs, Measure.prod_apply (hψm hs)]; rfl
  have hmeas : ∀ s : Set (Fin k → Mat d), MeasurableSet s →
      Measurable fun A ↦ P₀ {ω | ψ (A, ω) ∈ s} := fun s hs ↦ measurable_measure_prodMk_left (hψm hs)
  have key : ((π₀.prod π₀).prod (P₀.prod P₀)).map Φ = π.prod π := by
    rw [← h]
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply hΦm (hs.prod ht), Measure.prod_apply (hΦm (hs.prod ht)), hsec s hs, hsec t ht,
      ← lintegral_prod_mul (f := fun A ↦ P₀ {ω | ψ (A, ω) ∈ s}) (g := fun A ↦ P₀ {ω | ψ (A, ω) ∈ t})
        (hmeas s hs).aemeasurable (hmeas t ht).aemeasurable]
    refine lintegral_congr fun A ↦ ?_
    rw [← Measure.prod_prod]
    rfl
  rw [← key, integral_map hΦm.aemeasurable g.continuous.aestronglyMeasurable]
  exact (gnsplit_integral_prod_pair (π₀.prod π₀) P₀ P₀ Φ hΦm.aemeasurable g).symm

/-- **Two copies of the trunk identity**: `(π₀ ⊗ P₀) ∘ (A, ω) ↦ A · X ω = π` gives
`∫∫∫ g (A¹ · X ω, A² · X ω') d(π₀ ⊗ π₀) dP₀ dP₀ = ∫ g d(π ⊗ π)`. -/
theorem gnsplit_integral_pair_law {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {π₀ π : Measure (Fin k → Mat d)} [IsProbabilityMeasure π₀] {X : Ω₀ → Mat d}
    (hX : AEMeasurable X P₀) (h : (π₀.prod P₀).map (fun p i ↦ p.1 i * X p.2) = π)
    (g : ((Fin k → Mat d) × (Fin k → Mat d)) →ᵇ ℝ) :
    ∫ A, ∫ ω₀, ∫ ω₀', g ((fun j ↦ A.1 j * X ω₀), (fun j ↦ A.2 j * X ω₀')) ∂P₀ ∂P₀ ∂π₀.prod π₀ =
      ∫ z, g z ∂π.prod π := by
  have hXX : X =ᵐ[P₀] hX.mk X := hX.ae_eq_mk
  rw [← gnsplit_pair_law_aux hX.measurable_mk (by
    rw [← h]
    refine Measure.map_congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hXX] with p hp
    funext i
    simp only [hp]) g]
  refine integral_congr_ae (Eventually.of_forall fun A ↦ integral_congr_ae ?_)
  filter_upwards [hXX] with ω₀ h1
  exact integral_congr_ae (by filter_upwards [hXX] with ω₀' h2; simp only [h1, h2])

end IntermittentField
