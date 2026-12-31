module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Supports of images, products and Gaussian measures

Continuous images of points of the support lie in the support of the image measure; the product of
points of the supports lies in the support of the product measure; and a centred Gaussian measure on a
separable Banach space has `0` in its support (rotate the product `μ ⊗ μ` by `π/4`, which keeps it
invariant, at a point `(a, a)`). `sections/07-flat.tex:98-100` (the support `S` contains `0`). -/

public section

open MeasureTheory ProbabilityTheory Topology

namespace QuenchedIntermittency

theorem qianG_support_map {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] {ν : Measure X} {f : X → Y} (hf : Continuous f) (hfm : Measurable f) {x : X}
    (hx : x ∈ ν.support) : f x ∈ (ν.map f).support := by
  rw [Measure.mem_support_iff_forall] at hx ⊢
  intro U hU
  exact lt_of_lt_of_le (hx _ (hf.continuousAt hU)) (Measure.le_map_apply hfm.aemeasurable U)

theorem qianG_support_prod {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SigmaFinite μ]
    [SigmaFinite ν] {x : X} {y : Y} (hx : x ∈ μ.support) (hy : y ∈ ν.support) :
    (x, y) ∈ (μ.prod ν).support := by
  rw [Measure.mem_support_iff_forall] at hx hy ⊢
  intro U hU
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hU
  refine lt_of_lt_of_le ?_ (measure_mono hAB)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos (hx A hA).ne' (hy B hB).ne'

theorem qianG_support_pi {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} [∀ i, SigmaFinite (μ i)] {x : ∀ i, X i}
    (hx : ∀ i, x i ∈ (μ i).support) : x ∈ (Measure.pi μ).support := by
  classical
  rw [Measure.mem_support_iff_forall]
  intro U hU
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I, t, ht, hIU⟩ := hU
  refine lt_of_lt_of_le ?_ (measure_mono (s := Set.pi Set.univ fun i ↦ if i ∈ I then t i else Set.univ)
    (fun z hz ↦ hIU fun i hi ↦ by simpa [Finset.mem_coe.1 hi] using hz i (Set.mem_univ i)))
  rw [Measure.pi_pi]
  refine pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ ↦ ?_)
  have := (Measure.mem_support_iff_forall _).1 (hx i)
  by_cases hi : i ∈ I
  · simpa [hi] using (this _ (ht i)).ne'
  · simpa [hi] using (this _ Filter.univ_mem).ne'

/-- A centred Gaussian measure on a separable Banach space has `0` in its support. -/
theorem qianG_zero_mem_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsGaussian μ]
    (hμ : ∫ x, x ∂μ = 0) : (0 : E) ∈ μ.support := by
  obtain ⟨a, ha⟩ := Measure.nonempty_support (μ := μ) (IsProbabilityMeasure.ne_zero μ)
  have hrot := IsGaussian.map_rotation_eq_self (μ := μ) (by simpa using hμ) (-(Real.pi / 4))
  have h2 := qianG_support_map (ContinuousLinearMap.rotation (-(Real.pi / 4)) : E × E →L[ℝ] E × E).continuous
    (ContinuousLinearMap.continuous _).measurable (qianG_support_prod ha ha)
  rw [hrot] at h2
  have h3 := qianG_support_map continuous_fst measurable_fst h2
  rw [Measure.map_fst_prod, measure_univ, one_smul] at h3
  convert h3 using 1
  simp [ContinuousLinearMap.rotation_apply, Real.cos_pi_div_four, Real.sin_pi_div_four]

/-- A centred Gaussian measure on a separable Banach space is symmetric. -/
theorem qianG_map_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsGaussian μ]
    (hμ : ∫ x, x ∂μ = 0) : μ.map (fun x ↦ -x) = μ := by
  have hrot := IsGaussian.map_rotation_eq_self (μ := μ) (by simpa using hμ) Real.pi
  have hfst : (μ.prod μ).map Prod.fst = μ := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hrm : Measurable (ContinuousLinearMap.rotation Real.pi : E × E →L[ℝ] E × E) :=
    (ContinuousLinearMap.continuous _).measurable
  have h2 : (fun p : E × E ↦ -p.1) = Prod.fst ∘ (ContinuousLinearMap.rotation Real.pi : E × E →L[ℝ] E × E) := by
    funext p; simp [ContinuousLinearMap.rotation_apply]
  calc μ.map (fun x ↦ -x) = ((μ.prod μ).map Prod.fst).map (fun x ↦ -x) := by rw [hfst]
    _ = (μ.prod μ).map (fun p ↦ -p.1) := Measure.map_map measurable_neg measurable_fst
    _ = ((μ.prod μ).map (ContinuousLinearMap.rotation Real.pi : E × E →L[ℝ] E × E)).map Prod.fst := by
        rw [h2]; exact (Measure.map_map measurable_fst hrm).symm
    _ = μ := by rw [hrot, hfst]

end QuenchedIntermittency
