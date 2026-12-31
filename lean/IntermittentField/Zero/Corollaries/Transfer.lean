module

public import IntermittentField.Zero.Corollaries.Atoms
public import IntermittentField.Zero.Cells.Close
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import IntermittentField.Corollaries.Separated.Abstract

/-! # Transfer of the averaged limit clauses to the inviscid tuples (09:4–6)

`zcor_transfer`: let `ν_N` be probability measures with finitely many atoms on a countable space `Q` (the
cell indices of an average), `Z N q ω` the viscous and `Z₀ N q ω` the inviscid tuples, and `δ_N`
a bound for their distance with `‖δ_N‖_{L^q} ≤ 1/N` for `q ≤ N`. If the averaged expectations
`∫ ω, ∫ q, g (Z N q ω)` converge for bounded continuous `g` and for continuous `g` of polynomial
growth, so do those of `Z₀`, with the same limits (the `zcells_clauses` of the cell theorems 3.6 for
averages, without the conditional clause).
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace IntermittentField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The bounded-continuous and polynomial-growth clauses transfer between `L^q`-close arrays. -/
theorem zcor_clauses {A B : ℕ → Type*} [∀ N, MeasurableSpace (A N)] [∀ N, MeasurableSpace (B N)]
    (ν : ∀ N, Measure (A N)) (P : ∀ N, Measure (B N)) [∀ N, IsProbabilityMeasure (ν N)]
    [∀ N, IsProbabilityMeasure (P N)] (Z Z₀ : ∀ N, A N × B N → E)
    (hZ : ∀ᶠ N in atTop, AEMeasurable (Z N) ((ν N).prod (P N)))
    (hZ₀ : ∀ᶠ N in atTop, AEMeasurable (Z₀ N) ((ν N).prod (P N)))
    (hclose : ∀ q : ℝ, 1 ≤ q →
      Tendsto (fun N ↦ ∫⁻ p, ‖Z N p - Z₀ N p‖ₑ ^ q ∂(ν N).prod (P N)) atTop (𝓝 0))
    {Ω₁ : Type*} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) (Y : Ω₁ → E)
    (h2 : ∀ g : E →ᵇ ℝ, Tendsto (fun N ↦ ∫ p, g (Z N p) ∂(ν N).prod (P N)) atTop
      (𝓝 (∫ ω, g (Y ω) ∂P₁)))
    (h3 : ∀ g : E → ℝ, Continuous g → (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
      (∀ᶠ N in atTop, Integrable (fun p ↦ g (Z N p)) ((ν N).prod (P N))) ∧
        Tendsto (fun N ↦ ∫ p, g (Z N p) ∂(ν N).prod (P N)) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁))) :
    (∀ g : E →ᵇ ℝ, Tendsto (fun N ↦ ∫ p, g (Z₀ N p) ∂(ν N).prod (P N)) atTop
      (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
    (∀ g : E → ℝ, Continuous g → (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
      (∀ᶠ N in atTop, Integrable (fun p ↦ g (Z₀ N p)) ((ν N).prod (P N))) ∧
        Tendsto (fun N ↦ ∫ p, g (Z₀ N p) ∂(ν N).prod (P N)) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁))) := by
  have hμ : ∀ N, IsProbabilityMeasure ((ν N).prod (P N)) := fun N ↦ inferInstance
  have hprob := zlim_prob_of_hclose (fun N ↦ (ν N).prod (P N)) Z Z₀ hZ hZ₀ hclose
  have htight := zlim_tight_of_hlim (fun N ↦ (ν N).prod (P N)) Z hZ (fun g ↦ ∫ ω, g (Y ω) ∂P₁) h3
  refine ⟨zlim_tendsto_bcf_of_moment_close (fun N ↦ (ν N).prod (P N)) Z Z₀ hZ hZ₀ hprob htight
    (fun g ↦ ∫ ω, g (Y ω) ∂P₁) h2, fun g hg hgr ↦ ?_⟩
  exact zlim_tendsto_of_moment_close (fun N ↦ (ν N).prod (P N)) Z Z₀ hZ hZ₀ hclose
    (fun g ↦ ∫ ω, g (Y ω) ∂P₁) h3 g hg hgr

variable {Q Ω : Type*} [MeasurableSpace Q] [MeasurableSingletonClass Q] [Countable Q]
  [MeasurableSpace Ω]

/-- **Transfer for averages** (09:4–6): `Z N` and `Z₀ N` are indexed by the points `q` of a finitely
supported probability measure `ν N`; their distance is at most `δ N ω` and `‖δ N‖_{L^q} ≤ 1/N` for
`N ≥ q`. The averaged limit clauses for bounded continuous and polynomially growing `g` pass from
`Z` to `Z₀`. -/
theorem zcor_transfer (ν : ℕ → Measure Q) [∀ N, IsProbabilityMeasure (ν N)]
    (hfin : ∀ N, {q | ν N {q} ≠ 0}.Finite) (P : ℕ → Measure Ω)
    [∀ N, IsProbabilityMeasure (P N)] (Z Z₀ : ℕ → Q → Ω → E)
    (hZ : ∀ᶠ N in atTop, ∀ q, ν N {q} ≠ 0 → AEMeasurable (Z N q) (P N))
    (hZ₀ : ∀ᶠ N in atTop, ∀ q, ν N {q} ≠ 0 → AEMeasurable (Z₀ N q) (P N))
    (δ : ℕ → Ω → ℝ) (hδm : ∀ᶠ N in atTop, AEMeasurable (δ N) (P N))
    (hδ : ∀ᶠ N in atTop, ∀ q, ν N {q} ≠ 0 → ∀ᵐ ω ∂P N, ‖Z N q ω - Z₀ N q ω‖ ≤ δ N ω)
    (hnorm : ∀ q : ℝ, 1 ≤ q → ∀ᶠ N : ℕ in atTop,
      eLpNorm (δ N) (ENNReal.ofReal q) (P N) ≤ ENNReal.ofReal (1 / N))
    {Ω₁ : Type*} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) (Y : Ω₁ → E)
    (h2 : ∀ g : E →ᵇ ℝ, Tendsto (fun N ↦ ∫ ω, ∫ q, g (Z N q ω) ∂ν N ∂P N) atTop
      (𝓝 (∫ ω, g (Y ω) ∂P₁)))
    (h3 : ∀ g : E → ℝ, Continuous g → (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
      (∀ᶠ N in atTop, ∀ q, ν N {q} ≠ 0 → Integrable (fun ω ↦ g (Z N q ω)) (P N)) ∧
        Integrable (fun ω ↦ g (Y ω)) P₁ ∧
        Tendsto (fun N ↦ ∫ ω, ∫ q, g (Z N q ω) ∂ν N ∂P N) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁))) :
    (∀ g : E →ᵇ ℝ, Tendsto (fun N ↦ ∫ ω, ∫ q, g (Z₀ N q ω) ∂ν N ∂P N) atTop
      (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
    (∀ g : E → ℝ, Continuous g → (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
      (∀ᶠ N in atTop, ∀ q, ν N {q} ≠ 0 → Integrable (fun ω ↦ g (Z₀ N q ω)) (P N)) ∧
        Integrable (fun ω ↦ g (Y ω)) P₁ ∧
        Tendsto (fun N ↦ ∫ ω, ∫ q, g (Z₀ N q ω) ∂ν N ∂P N) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁))) := by
  have hZ' : ∀ᶠ N in atTop, AEMeasurable (fun p : Q × Ω ↦ Z N p.1 p.2) ((ν N).prod (P N)) :=
    hZ.mono fun N h ↦ zcor_aemeasurable_prod h
  have hZ₀' : ∀ᶠ N in atTop, AEMeasurable (fun p : Q × Ω ↦ Z₀ N p.1 p.2) ((ν N).prod (P N)) :=
    hZ₀.mono fun N h ↦ zcor_aemeasurable_prod h
  have hclose := fun q (hq : 1 ≤ q) ↦ zcells_tendsto_lintegral ν P (fun N p ↦ Z N p.1 p.2)
    (fun N p ↦ Z₀ N p.1 p.2) δ hδm (hδ.mono fun N h ↦ zcor_ae_prod h) hnorm hq
  have hbcf : ∀ {W : ℕ → Q → Ω → E} (g : E →ᵇ ℝ),
      (∀ᶠ N in atTop, AEMeasurable (fun p : Q × Ω ↦ W N p.1 p.2) ((ν N).prod (P N))) →
      ∀ᶠ N in atTop, ∫ ω, ∫ q, g (W N q ω) ∂ν N ∂P N = ∫ p, g (W N p.1 p.2) ∂(ν N).prod (P N) :=
    fun g hW ↦ hW.mono fun N h ↦ zcor_integral_prod (f := fun p ↦ g (_)) (Integrable.of_bound
      (g.continuous.measurable.comp_aemeasurable h).aestronglyMeasurable ‖g‖
      (ae_of_all _ fun z ↦ g.norm_coe_le_norm _))
  have hint : ∀ {W : ℕ → Q → Ω → E}, ∀ g : E → ℝ, Continuous g →
      (∀ᶠ N in atTop, AEMeasurable (fun p : Q × Ω ↦ W N p.1 p.2) ((ν N).prod (P N))) →
      (∀ᶠ N in atTop, ∀ q, ν N {q} ≠ 0 → Integrable (fun ω ↦ g (W N q ω)) (P N)) →
      ∀ᶠ N in atTop, Integrable (fun p : Q × Ω ↦ g (W N p.1 p.2)) ((ν N).prod (P N)) :=
    fun g hg hW hI ↦ by
      filter_upwards [hW, hI] with N h1 h2 using (by
        refine zcor_integrable_prod (hfin N).toFinset ?_ (hg.measurable.comp_aemeasurable h1) h2
        rw [Set.Finite.coe_toFinset]
        simpa [Set.compl_ofPred] using ae_iff.1 (zcor_ae_atom (ν N)))
  obtain ⟨c2, c3⟩ := zcor_clauses ν P (fun N p ↦ Z N p.1 p.2) (fun N p ↦ Z₀ N p.1 p.2) hZ' hZ₀'
    hclose P₁ Y (fun g ↦ (h2 g).congr' ((hbcf g hZ').mono fun N h ↦ h))
    (fun g hg hgr ↦ ⟨hint g hg hZ' (h3 g hg hgr).1, (h3 g hg hgr).2.2.congr'
      (((hint g hg hZ' (h3 g hg hgr).1).mono fun N h ↦ zcor_integral_prod (f := fun p ↦ g (Z N p.1 p.2)) h))⟩)
  refine ⟨fun g ↦ (c2 g).congr' ((hbcf g hZ₀').mono fun N h ↦ h.symm), fun g hg hgr ↦ ?_⟩
  obtain ⟨ci, ct⟩ := c3 g hg hgr
  refine ⟨ci.mono fun N hN q hq ↦ Corollaries.Separated.sep_ae_atom hN.prod_right_ae hq, (h3 g hg hgr).2.1,
    ct.congr' (ci.mono fun N h ↦ (zcor_integral_prod (f := fun p ↦ g (Z₀ N p.1 p.2)) h).symm)⟩

end IntermittentField
