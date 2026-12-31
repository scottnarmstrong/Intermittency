module

public import Mathlib.MeasureTheory.Integral.Prod

/-! # Fubini for two independent marked factors (`sections/10-second.tex:106-109`)

If `X` has the law `μ ⊗ ν`, then the expectation of `∫_D ∑ᵢ hᵢ(y) uᵢ(y, X₁) vᵢ(y, X₂) dy` is
`∫_D ∑ᵢ hᵢ(y) E[uᵢ(y, X₁)] E[vᵢ(y, X₂)] dy`, for factors dominated on `D` by integrable functions.
-/

public section

open MeasureTheory

namespace IntermittentField

/-- The expectation of `∫_D ∑ᵢ hᵢ uᵢ(·, X₁) vᵢ(·, X₂)` for independent `X₁`, `X₂`. -/
theorem scprof_fubini {Ω S T α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace T] [MeasurableSpace α] [Fintype ι] {P : Measure Ω} {μ : Measure S}
    {ν : Measure T} [SFinite μ] [SFinite ν] {ρ : Measure α} [SFinite ρ] {D : Set α}
    (hD : MeasurableSet D) {X : Ω → S × T} (hX : MeasurePreserving X P (μ.prod ν))
    {h : ι → α → ℝ} {u : ι → α × S → ℝ} {v : ι → α × T → ℝ}
    (hh : ∀ i, IntegrableOn (h i) D ρ) (hu : ∀ i, Measurable (u i)) (hv : ∀ i, Measurable (v i))
    {G : S → ℝ} {H : T → ℝ} (hG : Integrable G μ) (hH : Integrable H ν)
    (huG : ∀ᵐ s ∂μ, ∀ y ∈ D, ∀ i, |u i (y, s)| ≤ G s)
    (hvH : ∀ᵐ t ∂ν, ∀ y ∈ D, ∀ i, |v i (y, t)| ≤ H t) :
    Integrable (fun ω ↦ ∫ y in D, ∑ i, h i y * (u i (y, (X ω).1) * v i (y, (X ω).2)) ∂ρ) P ∧
      IntegrableOn (fun y ↦ ∑ i, h i y * ((∫ s, u i (y, s) ∂μ) * ∫ t, v i (y, t) ∂ν)) D ρ ∧
      ∫ ω, ∫ y in D, ∑ i, h i y * (u i (y, (X ω).1) * v i (y, (X ω).2)) ∂ρ ∂P =
        ∫ y in D, ∑ i, h i y * ((∫ s, u i (y, s) ∂μ) * ∫ t, v i (y, t) ∂ν) ∂ρ := by
  set F : α × (S × T) → ℝ := fun q ↦ ∑ i, h i q.1 * (u i (q.1, q.2.1) * v i (q.1, q.2.2)) with hF
  have hFi : Integrable F ((ρ.restrict D).prod (μ.prod ν)) := by
    refine integrable_finsetSum _ fun i _ ↦ ?_
    refine ((hh i).norm.mul_prod (hG.mul_prod hH)).mono' ?_ ?_
    · exact (hh i).aestronglyMeasurable.comp_fst.mul
        (((hu i).comp (measurable_fst.prodMk measurable_snd.fst)).mul
          ((hv i).comp (measurable_fst.prodMk measurable_snd.snd))).aestronglyMeasurable
    have h1 : ∀ᵐ q ∂(ρ.restrict D).prod (μ.prod ν), q.1 ∈ D :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hD)
    have h2 : ∀ᵐ q ∂(ρ.restrict D).prod (μ.prod ν), ∀ y ∈ D, ∀ i, |u i (y, q.2.1)| ≤ G q.2.1 :=
      (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae huG
    have h3 : ∀ᵐ q ∂(ρ.restrict D).prod (μ.prod ν), ∀ y ∈ D, ∀ i, |v i (y, q.2.2)| ≤ H q.2.2 :=
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).ae hvH
    filter_upwards [h1, h2, h3] with q hq hq2 hq3
    have hu' := hq2 q.1 hq i
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hu' (hq3 q.1 hq i) (norm_nonneg _)
      ((abs_nonneg _).trans hu')) (norm_nonneg _)
  have hI : Integrable (fun p ↦ ∫ y in D, F (y, p) ∂ρ) (μ.prod ν) := hFi.integral_prod_right
  have hae : (fun y ↦ ∫ p, F (y, p) ∂μ.prod ν) =ᵐ[ρ.restrict D]
      fun y ↦ ∑ i, h i y * ((∫ s, u i (y, s) ∂μ) * ∫ t, v i (y, t) ∂ν) := by
    filter_upwards [ae_restrict_mem hD] with y hy
    have hui : ∀ i, Integrable (fun s ↦ u i (y, s)) μ := fun i ↦
      hG.mono' ((hu i).comp measurable_prodMk_left).aestronglyMeasurable
        (huG.mono fun s hs ↦ hs y hy i)
    have hvi : ∀ i, Integrable (fun t ↦ v i (y, t)) ν := fun i ↦
      hH.mono' ((hv i).comp measurable_prodMk_left).aestronglyMeasurable
        (hvH.mono fun t ht ↦ ht y hy i)
    simp only [hF]
    rw [integral_finsetSum _ fun i _ ↦ ((hui i).mul_prod (hvi i)).const_mul _]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_const_mul, integral_prod_mul (fun s ↦ u i (y, s)) fun t ↦ v i (y, t)]
  refine ⟨hX.integrable_comp_of_integrable hI, hFi.integral_prod_left.congr hae, ?_⟩
  have h1 : ∫ ω, ∫ y in D, F (y, X ω) ∂ρ ∂P = ∫ p, ∫ y in D, F (y, p) ∂ρ ∂μ.prod ν := by
    rw [← hX.map_eq, integral_map hX.aemeasurable (hX.map_eq.symm ▸ hI.aestronglyMeasurable)]
  refine h1.trans ?_
  rw [← integral_integral_swap (f := fun y p ↦ F (y, p)) hFi]
  exact integral_congr_ae hae

end IntermittentField
