module

public import IntermittentField.Inviscid.Uniqueness.Determination
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.TietzeExtension

/-! # Vector measures supported on a compact set: approximation of test functions

For a vector measure `ν` on a metric space with `ν E = ν (E ∩ K)`, `K` compact, the integral of a
continuous function depends continuously on the function in the sup norm on `K`; so `ν` is
determined by the integrals of a family of continuous functions that is dense in the sup norm on
`K`. Such a countable family exists (`C(K, ℝ)` is separable; Tietze).
-/

public section

open MeasureTheory
open scoped BoundedContinuousFunction

namespace IntermittentField

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- The variation of a measure supported on `K` is carried by `K`. -/
theorem ivuniq_ae_mem {K : Set X} (hK : IsClosed K) {ν : VectorMeasure X F}
    (hν : ∀ E, MeasurableSet E → ν E = ν (E ∩ K)) : ∀ᵐ x ∂ν.variation, x ∈ K := by
  rw [ae_iff]
  refine (VectorMeasure.variation_apply_eq_zero hK.measurableSet.compl).2 fun t ht htm ↦ ?_
  have : t ∩ K = ∅ := Set.eq_empty_of_subset_empty fun x hx ↦ ht hx.1 hx.2
  rw [hν t htm, this, VectorMeasure.empty]

/-- A continuous function is integrable against a vector measure supported on a compact set. -/
theorem ivuniq_integrable {K : Set X} (hK : IsCompact K) {ν : VectorMeasure X F}
    (hν : ∀ E, MeasurableSet E → ν E = ν (E ∩ K)) {f : X → ℝ} (hf : Continuous f) :
    ν.Integrable f := by
  have := ivuniq_isFiniteMeasure_variation ν
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    ((ivuniq_ae_mem hK.isClosed hν).mono hC)

/-- The integral of a continuous function against a measure supported on `K` is controlled by the
sup norm on `K`. -/
theorem ivuniq_norm_integral_sub_le {K : Set X} (hK : IsCompact K) {ν : VectorMeasure X F}
    (hν : ∀ E, MeasurableSet E → ν E = ν (E ∩ K)) {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ x ∈ K, |f x - g x| ≤ δ) :
    ‖∫ᵛ x, f x ∂•ν - ∫ᵛ x, g x ∂•ν‖ ≤ δ * ν.variation.real Set.univ := by
  have := ivuniq_isFiniteMeasure_variation ν
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  rw [← VectorMeasure.integral_sub (ivuniq_integrable hK hν hf) (ivuniq_integrable hK hν hg)]
  refine (VectorMeasure.norm_integral_le_of_norm_le_const (C := δ)
    ((ivuniq_ae_mem hK.isClosed hν).mono fun x hx ↦ hδ x hx)).trans ?_
  have hB : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := F)‖ ≤ 1 := ContinuousLinearMap.opNorm_lsmul_le
  have := measureReal_nonneg (μ := ν.variation) (s := Set.univ)
  have := mul_le_mul_of_nonneg_left hB hδ0
  nlinarith

omit [MeasurableSpace X] [BorelSpace X] in
/-- A countable family of continuous functions which is dense in the sup norm on a compact set
`K`. -/
theorem ivuniq_exists_dense {K : Set X} (hK : IsCompact K) :
    ∃ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) ∧
      ∀ g : X → ℝ, Continuous g → ∀ δ > 0, ∃ n, ∀ x ∈ K, |g x - f n x| ≤ δ := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : SecondCountableTopology K := inferInstance
  choose e he using fun n : ℕ ↦ ContinuousMap.exists_restrict_eq (Y := ℝ) hK.isClosed
    (TopologicalSpace.denseSeq C(K, ℝ) n)
  refine ⟨fun n ↦ e n, fun n ↦ (e n).continuous, fun g hg δ hδ ↦ ?_⟩
  obtain ⟨n, hn⟩ := Metric.denseRange_iff.1 (TopologicalSpace.denseRange_denseSeq C(K, ℝ))
    (⟨fun x : K ↦ g x, hg.comp continuous_subtype_val⟩ : C(K, ℝ)) δ hδ
  refine ⟨n, fun x hx ↦ ?_⟩
  have := ContinuousMap.dist_apply_le_dist (f := (⟨fun x : K ↦ g x, hg.comp continuous_subtype_val⟩ :
    C(K, ℝ))) (g := TopologicalSpace.denseSeq C(K, ℝ) n) ⟨x, hx⟩
  rw [← he n] at this hn
  exact (Real.dist_eq _ _ ▸ this).trans hn.le

/-- A vector measure supported on the compact set `K` is determined by its integrals of the
members of a family of continuous functions that is dense in the sup norm on `K`. -/
theorem ivuniq_eq_of_dense {K : Set X} (hK : IsCompact K) {ν ν' : VectorMeasure X F}
    (hν : ∀ E, MeasurableSet E → ν E = ν (E ∩ K))
    (hν' : ∀ E, MeasurableSet E → ν' E = ν' (E ∩ K)) {f : ℕ → X → ℝ} (hfc : ∀ n, Continuous (f n))
    (hdense : ∀ g : X → ℝ, Continuous g → ∀ δ > 0, ∃ n, ∀ x ∈ K, |g x - f n x| ≤ δ)
    (h : ∀ n, ∫ᵛ x, f n x ∂•ν = ∫ᵛ x, f n x ∂•ν') : ν = ν' := by
  refine ivuniq_ext ν ν' fun g ↦ eq_of_forall_dist_le fun ε hε ↦ ?_
  have := ivuniq_isFiniteMeasure_variation ν
  have := ivuniq_isFiniteMeasure_variation ν'
  set C := ν.variation.real Set.univ + ν'.variation.real Set.univ + 1
  have hC : 0 < C := by positivity
  obtain ⟨n, hn⟩ := hdense g g.continuous (ε / C) (by positivity)
  have h1 := ivuniq_norm_integral_sub_le hK hν g.continuous (hfc n) (by positivity) hn
  have h2 := ivuniq_norm_integral_sub_le hK hν' (hfc n) g.continuous (by positivity)
    fun x hx ↦ (abs_sub_comm _ _).trans_le (hn x hx)
  rw [dist_eq_norm]
  calc ‖∫ᵛ x, g x ∂•ν - ∫ᵛ x, g x ∂•ν'‖
      = ‖(∫ᵛ x, g x ∂•ν - ∫ᵛ x, f n x ∂•ν) + (∫ᵛ x, f n x ∂•ν' - ∫ᵛ x, g x ∂•ν')‖ := by
        rw [h n]; abel_nf
    _ ≤ ε / C * ν.variation.real Set.univ + ε / C * ν'.variation.real Set.univ :=
        (norm_add_le _ _).trans (add_le_add h1 h2)
    _ ≤ ε := by
        rw [← mul_add, div_mul_eq_mul_div, div_le_iff₀ hC]
        nlinarith

end IntermittentField
