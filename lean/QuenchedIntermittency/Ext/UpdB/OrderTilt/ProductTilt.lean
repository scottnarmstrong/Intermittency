module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Independence.Integration

/-! # The product tilt of independent coordinates

Section 11, Step 6b (`12-order.tex:269–289`). For independent coordinates `X i` and a finite set
`I`, the exponential tilt by `∑_{i ∈ I} φ i (X i)` is again a probability measure under which the
coordinates are independent. The coordinates in `I` have their own tilted laws, and the other
coordinates keep their laws.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace QuenchedIntermittency.OrderTilt

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {𝓧 : ι → Type*}
  [∀ i, MeasurableSpace (𝓧 i)] {X : ∀ i, Ω → 𝓧 i} {φ : ∀ i, 𝓧 i → ℝ} {I : Finset ι}

private theorem integral_exp_sum (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hφ : ∀ i, Measurable (φ i)) (I : Finset ι) :
    ∫ ω, Real.exp (∑ i ∈ I, φ i (X i ω)) ∂μ = ∏ i ∈ I, ∫ ω, Real.exp (φ i (X i ω)) ∂μ := by
  have h := (hind.comp φ hφ).mgf_sum (t := 1) (fun i ↦ (hφ i).comp (hX i)) I
  simpa only [mgf, one_mul, Finset.sum_apply, Function.comp_apply] using h

/-- The density of the product tilt is the product of the densities of the coordinates:
`dP_K/dP = exp ∑_{i ∈ I} (φ i (X i) - log E exp (φ i (X i)))`. -/
theorem tilted_sum_eq_withDensity (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hφ : ∀ i, Measurable (φ i))
    (hint : ∀ i ∈ I, Integrable (fun ω ↦ Real.exp (φ i (X i ω))) μ) :
    μ.tilted (fun ω ↦ ∑ i ∈ I, φ i (X i ω)) = μ.withDensity fun ω ↦ ENNReal.ofReal
      (Real.exp (∑ i ∈ I, (φ i (X i ω) - Real.log (∫ ω, Real.exp (φ i (X i ω)) ∂μ)))) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  unfold Measure.tilted
  congr 1
  funext ω
  rw [integral_exp_sum hX hind hφ, Finset.sum_sub_distrib, Real.exp_sub,
    Real.exp_sum I fun i ↦ Real.log _]
  congr 2
  exact Finset.prod_congr rfl fun i hi ↦ (Real.exp_log (integral_exp_pos (hint i hi))).symm

open Classical in
/-- The probability of a finite rectangle under the product tilt. -/
private theorem tilted_sum_rectangle (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hφ : ∀ i, Measurable (φ i))
    (hint : ∀ i ∈ I, Integrable (fun ω ↦ Real.exp (φ i (X i ω))) μ) (S : Finset ι)
    {A : ∀ i, Set (𝓧 i)} (hA : ∀ i ∈ S, MeasurableSet (A i)) :
    μ.tilted (fun ω ↦ ∑ i ∈ I, φ i (X i ω)) (⋂ i ∈ S, X i ⁻¹' A i) =
      ∏ i ∈ S, if i ∈ I then (μ.map (X i)).tilted (φ i) (A i) else μ.map (X i) (A i) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let m (i : ι) := ∫ ω, Real.exp (φ i (X i ω)) ∂μ
  let g (i : ι) (x : 𝓧 i) := ENNReal.ofReal (Real.exp (φ i x) / m i)
  let A' (i : ι) := if i ∈ S then A i else Set.univ
  let h (i : ι) (x : 𝓧 i) : ℝ≥0∞ := (A' i).indicator (fun x ↦ if i ∈ I then g i x else 1) x
  have hA' (i : ι) : MeasurableSet (A' i) := by
    by_cases hi : i ∈ S
    · simp only [A', hi, ite_true, hA i hi]
    · simp only [A', hi, ite_false, MeasurableSet.univ]
  have hg (i : ι) : Measurable (g i) := ((hφ i).exp.div_const _).ennreal_ofReal
  have hh (i : ι) : Measurable (h i) := by
    refine Measurable.indicator ?_ (hA' i)
    by_cases hi : i ∈ I
    · simpa only [hi, ite_true] using hg i
    · simp only [hi, ite_false, measurable_const]
  have hmap (i : ι) : ∫ x, Real.exp (φ i x) ∂μ.map (X i) = m i :=
    integral_map (hX i).aemeasurable (hφ i).exp.aestronglyMeasurable
  have hone (i : ι) : ∫⁻ ω, h i (X i ω) ∂μ =
      if i ∈ I then (μ.map (X i)).tilted (φ i) (A' i) else μ.map (X i) (A' i) := by
    rw [← lintegral_map (hh i) (hX i), lintegral_indicator (hA' i)]
    by_cases hi : i ∈ I
    · simp only [hi, ite_true]
      rw [tilted_apply' _ _ (hA' i), hmap]
    · simp only [hi, ite_false, lintegral_one, Measure.restrict_apply_univ]
  have hSm : MeasurableSet (⋂ i ∈ S, X i ⁻¹' A i) :=
    S.measurableSet_biInter fun i hi ↦ hX i (hA i hi)
  have hpt (ω : Ω) : (⋂ i ∈ S, X i ⁻¹' A i).indicator (fun ω ↦ ENNReal.ofReal
      (Real.exp (∑ i ∈ I, φ i (X i ω)) / ∫ ω, Real.exp (∑ i ∈ I, φ i (X i ω)) ∂μ)) ω =
      ∏ i ∈ S ∪ I, h i (X i ω) := by
    by_cases hω : ω ∈ ⋂ i ∈ S, X i ⁻¹' A i
    · have hmem (i : ι) : X i ω ∈ A' i := by
        by_cases hi : i ∈ S
        · simpa only [A', hi, ite_true] using show X i ω ∈ A i from Set.mem_iInter₂.1 hω i hi
        · simp only [A', hi, ite_false, Set.mem_univ]
      rw [Set.indicator_of_mem hω, integral_exp_sum hX hind hφ, Real.exp_sum,
        ← Finset.prod_div_distrib, ENNReal.ofReal_prod_of_nonneg fun i _ ↦
          div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
      simp only [h, Set.indicator_of_mem (hmem _)]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.2 Finset.subset_union_right]
    · rw [Set.indicator_of_notMem hω]
      obtain ⟨i, hi, hn⟩ : ∃ i ∈ S, X i ω ∉ A i := by simpa using hω
      refine (Finset.prod_eq_zero (Finset.mem_union_left I hi) ?_).symm
      refine Set.indicator_of_notMem ?_ _
      simpa only [A', hi, ite_true] using hn
  rw [tilted_apply' _ _ hSm, ← lintegral_indicator hSm]
  simp only [hpt]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun (S ∪ I) (fun i ω ↦ h i (X i ω))
    (hind.comp h hh) fun i ↦ (hh i).comp (hX i)]
  simp only [hone]
  rw [← Finset.prod_subset Finset.subset_union_left]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp only [A', hi, ite_true]
  · intro i hi hiS
    have hiI := (Finset.mem_union.1 hi).resolve_left hiS
    have hprob : IsProbabilityMeasure (μ.map (X i)) :=
      (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).2 this
    have hi' : Integrable (fun x ↦ Real.exp (φ i x)) (μ.map (X i)) :=
      (integrable_map_measure (hφ i).exp.aestronglyMeasurable (hX i).aemeasurable).2 (hint i hiI)
    have := isProbabilityMeasure_tilted hi'
    simp only [A', hiS, hiI, ite_true, ite_false, measure_univ]

/-- **The product tilt.** Let `X i` be independent coordinates and let `I` be finite. Under the
exponential tilt by `∑_{i ∈ I} φ i (X i)`, which is a probability measure, the coordinates are
independent; for `i ∈ I` the law of `X i` is its tilt by `φ i`, and for `i ∉ I` it is unchanged. -/
theorem productTilt (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hφ : ∀ i, Measurable (φ i))
    (hint : ∀ i ∈ I, Integrable (fun ω ↦ Real.exp (φ i (X i ω))) μ) :
    let ν := μ.tilted (fun ω ↦ ∑ i ∈ I, φ i (X i ω))
    IsProbabilityMeasure ν ∧ iIndepFun X ν ∧
      (∀ i ∈ I, ν.map (X i) = (μ.map (X i)).tilted (φ i)) ∧
      ∀ i ∉ I, ν.map (X i) = μ.map (X i) := by
  classical
  intro ν
  have hrect (S : Finset ι) {A : ∀ i, Set (𝓧 i)} (hA : ∀ i ∈ S, MeasurableSet (A i)) :=
    tilted_sum_rectangle hX hind hφ hint S hA
  have hsingle (i : ι) (B : Set (𝓧 i)) (hB : MeasurableSet B) : ν (X i ⁻¹' B) =
      if i ∈ I then (μ.map (X i)).tilted (φ i) B else μ.map (X i) B := by
    have h := hrect {i} (A := Function.update (fun _ ↦ Set.univ) i B) fun j hj ↦ by
      obtain rfl := Finset.mem_singleton.1 hj
      rwa [Function.update_self]
    rw [Finset.prod_singleton, Function.update_self] at h
    rw [← h]
    congr 1
    ext ω
    simp
  refine ⟨⟨?_⟩, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have h := hrect ∅ (A := fun _ ↦ Set.univ) fun i hi ↦ absurd hi (Finset.notMem_empty i)
    simpa using h
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S A hA
    refine (hrect S hA).trans (Finset.prod_congr rfl fun i hi ↦ (hsingle i _ (hA i hi)).symm)
  · refine Measure.ext fun B hB ↦ ?_
    rw [Measure.map_apply (hX i) hB, hsingle i B hB, ite_eq_left hi]
  · refine Measure.ext fun B hB ↦ ?_
    rw [Measure.map_apply (hX i) hB, hsingle i B hB, ite_eq_right hi]

end QuenchedIntermittency.OrderTilt
