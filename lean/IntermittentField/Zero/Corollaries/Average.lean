module

public import IntermittentField.Zero.Corollaries.Transfer
public import IntermittentField.Zero.Transfer.CellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Genealogy.Descent.Startup

/-! # Cell averages: the transfer for `cellAvg` (09:6)

`zcor_transfer_cellAvg` is `zcor_transfer` for the uniform law on the finite nonempty sets of cell
indices `I N`, in the form of the statements of Corollary 3.7: expectations of `cellAvg (I N)`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology AnomalousScaling
open scoped ENNReal BoundedContinuousFunction

namespace IntermittentField

variable {d : ℕ}

/-- The index set of the cells of scale `n` of `□_k` is nonempty for `n ≤ k`. -/
theorem zcor_cellIndex_nonempty {n k : ℤ} (h : n ≤ k) : (cellIndex d n k).Nonempty :=
  ⟨cellOf n 0, gndesc_cellOf_mem h (by simp only [gndesc_mem_cube_iff, Pi.zero_apply, sub_self, abs_zero]; intro i; positivity)⟩

/-- The atoms of the uniform law on a finite set are its points. -/
theorem zcor_uniformOn_atom {I : Set (Fin d → ℤ)} (hI : I.Finite) {q : Fin d → ℤ} :
    uniformOn I {q} ≠ 0 ↔ q ∈ I := by
  rw [Ne, uniformOn_eq_zero_iff hI, Set.inter_singleton_eq_empty, not_not]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω]

/-- The uniform law on a finite set is supported on it. -/
theorem zcor_uniformOn_compl {I : Set (Fin d → ℤ)} (hI : I.Finite) :
    uniformOn I (↑hI.toFinset : Set (Fin d → ℤ))ᶜ = 0 := by
  rw [uniformOn_eq_zero_iff hI]
  ext q
  simp

/-- The expectation of a cell average is the iterated integral against the uniform law. -/
theorem zcor_cellAvg_eq (P : Measure Ω) [IsProbabilityMeasure P] {I : Set (Fin d → ℤ)}
    (hI : I.Finite) (hne : I.Nonempty) (f : (Fin d → ℤ) → Ω → ℝ)
    (hf : ∀ y ∈ I, Integrable (f y) P) :
    ∫ ω, cellAvg I (fun y ↦ f y ω) ∂P = ∫ ω, ∫ q, f q ω ∂uniformOn I ∂P := by
  have : IsProbabilityMeasure (uniformOn I) := isProbabilityMeasure_uniformOn hI hne
  rw [zlim_cellAvg_eq_integral P I hI f hf]
  exact (zcor_integral_prod (f := fun p ↦ f p.1 p.2) (zcor_integrable_prod hI.toFinset
    (zcor_uniformOn_compl hI) (zcor_aemeasurable_prod fun q hq ↦
      (hf q ((zcor_uniformOn_atom hI).1 hq)).aemeasurable) fun q hq ↦
      hf q ((zcor_uniformOn_atom hI).1 hq))).symm

/-- **Transfer for cell averages** (09:4–6): `zcor_transfer` for the uniform laws on the finite
nonempty sets `I N` of cell indices, in the form `∫ ω, cellAvg (I N) (fun y ↦ g (Z N y ω)) ∂P N` of
the statements of Corollary 3.7. -/
theorem zcor_transfer_cellAvg (I : ℕ → Set (Fin d → ℤ)) (hI : ∀ N, (I N).Finite)
    (hne : ∀ N, (I N).Nonempty) (P : ℕ → Measure Ω) [∀ N, IsProbabilityMeasure (P N)]
    (Z Z₀ : ℕ → (Fin d → ℤ) → Ω → E)
    (hZ : ∀ᶠ N in atTop, ∀ y ∈ I N, AEMeasurable (Z N y) (P N))
    (hZ₀ : ∀ᶠ N in atTop, ∀ y ∈ I N, AEMeasurable (Z₀ N y) (P N))
    (δ : ℕ → Ω → ℝ) (hδm : ∀ᶠ N in atTop, AEMeasurable (δ N) (P N))
    (hδ : ∀ᶠ N in atTop, ∀ y ∈ I N, ∀ᵐ ω ∂P N, ‖Z N y ω - Z₀ N y ω‖ ≤ δ N ω)
    (hnorm : ∀ q : ℝ, 1 ≤ q → ∀ᶠ N : ℕ in atTop,
      eLpNorm (δ N) (ENNReal.ofReal q) (P N) ≤ ENNReal.ofReal (1 / N))
    {Ω₁ : Type*} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) (Y : Ω₁ → E)
    (h2 : ∀ g : E →ᵇ ℝ, Tendsto (fun N ↦ ∫ ω, cellAvg (I N) (fun y ↦ g (Z N y ω)) ∂P N) atTop
      (𝓝 (∫ ω, g (Y ω) ∂P₁)))
    (h3 : ∀ g : E → ℝ, Continuous g → (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
      (∀ᶠ N in atTop, ∀ y ∈ I N, Integrable (fun ω ↦ g (Z N y ω)) (P N)) ∧
        Integrable (fun ω ↦ g (Y ω)) P₁ ∧
        Tendsto (fun N ↦ ∫ ω, cellAvg (I N) (fun y ↦ g (Z N y ω)) ∂P N) atTop
          (𝓝 (∫ ω, g (Y ω) ∂P₁))) :
    (∀ g : E →ᵇ ℝ, Tendsto (fun N ↦ ∫ ω, cellAvg (I N) (fun y ↦ g (Z₀ N y ω)) ∂P N) atTop
      (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
    (∀ g : E → ℝ, Continuous g → (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
      (∀ᶠ N in atTop, ∀ y ∈ I N, Integrable (fun ω ↦ g (Z₀ N y ω)) (P N)) ∧
        Integrable (fun ω ↦ g (Y ω)) P₁ ∧
        Tendsto (fun N ↦ ∫ ω, cellAvg (I N) (fun y ↦ g (Z₀ N y ω)) ∂P N) atTop
          (𝓝 (∫ ω, g (Y ω) ∂P₁))) := by
  have hν : ∀ N, IsProbabilityMeasure (uniformOn (I N)) := fun N ↦
    isProbabilityMeasure_uniformOn (hI N) (hne N)
  have hat : ∀ N q, uniformOn (I N) {q} ≠ 0 → q ∈ I N := fun N q ↦ (zcor_uniformOn_atom (hI N)).1
  have hat' : ∀ N q, q ∈ I N → uniformOn (I N) {q} ≠ 0 := fun N q ↦ (zcor_uniformOn_atom (hI N)).2
  have hbd : ∀ {W : ℕ → (Fin d → ℤ) → Ω → E} (g : E →ᵇ ℝ),
      (∀ᶠ N in atTop, ∀ y ∈ I N, AEMeasurable (W N y) (P N)) →
      ∀ᶠ N in atTop, ∫ ω, cellAvg (I N) (fun y ↦ g (W N y ω)) ∂P N =
        ∫ ω, ∫ q, g (W N q ω) ∂uniformOn (I N) ∂P N := fun g hW ↦ hW.mono fun N h ↦
    zcor_cellAvg_eq (P N) (hI N) (hne N) _ fun y hy ↦ Integrable.of_bound
      (g.continuous.measurable.comp_aemeasurable (h y hy)).aestronglyMeasurable ‖g‖
      (ae_of_all _ fun z ↦ g.norm_coe_le_norm _)
  have hpl : ∀ {W : ℕ → (Fin d → ℤ) → Ω → E} (g : E → ℝ),
      (∀ᶠ N in atTop, ∀ y ∈ I N, Integrable (fun ω ↦ g (W N y ω)) (P N)) →
      ∀ᶠ N in atTop, ∫ ω, cellAvg (I N) (fun y ↦ g (W N y ω)) ∂P N =
        ∫ ω, ∫ q, g (W N q ω) ∂uniformOn (I N) ∂P N := fun g hW ↦ hW.mono fun N h ↦
    zcor_cellAvg_eq (P N) (hI N) (hne N) _ h
  obtain ⟨c2, c3⟩ := zcor_transfer (fun N ↦ uniformOn (I N)) (fun N ↦ (hI N).subset fun q hq ↦
    (zcor_uniformOn_atom (hI N)).1 hq) P Z Z₀ (hZ.mono fun N h q hq ↦ h q (hat N q hq))
    (hZ₀.mono fun N h q hq ↦ h q (hat N q hq)) δ hδm
    (hδ.mono fun N h q hq ↦ h q (hat N q hq)) hnorm P₁ Y
    (fun g ↦ (h2 g).congr' ((hbd g hZ).mono fun N h ↦ h))
    (fun g hg hgr ↦ ⟨(h3 g hg hgr).1.mono fun N h q hq ↦ h q (hat N q hq), (h3 g hg hgr).2.1,
      (h3 g hg hgr).2.2.congr' (hpl g (h3 g hg hgr).1)⟩)
  refine ⟨fun g ↦ (c2 g).congr' ((hbd g hZ₀).mono fun N h ↦ h.symm), fun g hg hgr ↦ ?_⟩
  obtain ⟨ci, ci1, ct⟩ := c3 g hg hgr
  have ci' : ∀ᶠ N in atTop, ∀ y ∈ I N, Integrable (fun ω ↦ g (Z₀ N y ω)) (P N) :=
    ci.mono fun N h y hy ↦ h y (hat' N y hy)
  exact ⟨ci', ci1, ct.congr' ((hpl g ci').mono fun N h ↦ h.symm)⟩

end IntermittentField
