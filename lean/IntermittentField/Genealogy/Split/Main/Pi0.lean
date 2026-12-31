module

public import IntermittentField.Genealogy.Split.Basic
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct

/-! # Edge products and the law `π` (Step 5 of Lemma 9.2, `06:92`)

The edge products of an edge family are a.e. measurable, and a law identity `(π₀ ⊗ P₀) ∘ ((A, ω₀) ↦ A · X ω₀) = π`
gives the iterated integral that `gnsplit_propagate` has on its right-hand side. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter MatrixChaos
open scoped BoundedContinuousFunction

namespace IntermittentField

variable {d : ℕ}

/-- The edge products of an edge family are a.e. measurable. -/
theorem gnsplit_aemeasurable_edgeProduct {m : ℕ} (T : RootedMetricTree m) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Ξ : Sym2 T.V → Ω → Mat d} (h : ∀ E ∈ T.G.edgeSet, AEMeasurable (Ξ E) P)
    (v : T.V) : AEMeasurable (fun ω ↦ T.edgeProduct (fun E ↦ Ξ E ω) v) P := by
  have : SecondCountableTopology (Mat d) := inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have key : ∀ l : List (Sym2 T.V), (∀ E ∈ l, E ∈ T.G.edgeSet) →
      AEMeasurable (fun ω ↦ (l.map fun E ↦ Ξ E ω).prod) P := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons E l ih =>
      intro hl
      simp only [List.map_cons, List.prod_cons]
      exact (continuous_mul (M := Mat d)).measurable.comp_aemeasurable
        ((h E (hl E (by simp))).prodMk (ih fun F hF ↦ hl F (by simp [hF])))
  refine key _ fun E hE ↦ ?_
  rw [List.mem_reverse] at hE
  exact (T.path v).edges_subset_edgeSet hE

/-- The iterated integral of `A · X₀` against `π₀ ⊗ P₀` is the integral against the image law `π`. -/
theorem gnsplit_integral_law {k : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {π₀ π : Measure (Fin k → Mat d)} [IsProbabilityMeasure π₀] {X : Ω₀ → Mat d}
    (hX : AEMeasurable X P₀) (h : (π₀.prod P₀).map (fun p i ↦ p.1 i * X p.2) = π) (g : (Fin k → Mat d) →ᵇ ℝ) :
    ∫ A, ∫ ω₀, g (fun j ↦ A j * X ω₀) ∂P₀ ∂π₀ = ∫ x, g x ∂π := by
  have : SecondCountableTopology (Mat d) := inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hψ : AEMeasurable (fun (p : (Fin k → Mat d) × Ω₀) i ↦ p.1 i * X p.2) (π₀.prod P₀) := by
    refine aemeasurable_pi_iff.2 fun i ↦ ?_
    have h1 : AEMeasurable (fun p : (Fin k → Mat d) × Ω₀ ↦ p.1 i) (π₀.prod P₀) :=
      ((measurable_pi_apply i).comp measurable_fst).aemeasurable
    exact (continuous_mul (M := Mat d)).measurable.comp_aemeasurable
      (h1.prodMk (hX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
  rw [← h, integral_map hψ g.continuous.aestronglyMeasurable, integral_prod]
  exact Integrable.of_bound (g.continuous.comp_aestronglyMeasurable hψ.aestronglyMeasurable) ‖g‖
    (Eventually.of_forall fun _ ↦ g.norm_coe_le_norm _)

end IntermittentField
