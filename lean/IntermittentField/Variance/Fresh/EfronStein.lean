module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.Tactic.Ring

/-! # Efron–Stein for bounded functions of independent coordinates

Partial integration over a finite set of coordinates gives the tensorization
of variance used in §9, proof of Corollary 3.12(b), Step 2.
-/

public section

open MeasureTheory ProbabilityTheory Function

namespace IntermittentField.Variance

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

private def BoundedMeasurable (f : (∀ i, X i) → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

private theorem bounded_integrable {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] {f : (∀ i, X i) → ℝ}
    (hf : BoundedMeasurable f) {g : Ω → (∀ i, X i)} (hg : Measurable g) :
    Integrable (fun x ↦ f (g x)) ν := by
  obtain ⟨C, hC⟩ := hf.2
  exact Integrable.of_bound (hf.1.comp hg).aestronglyMeasurable C (.of_forall fun x ↦ hC (g x))

private theorem bounded_sq {f : (∀ i, X i) → ℝ} (hf : BoundedMeasurable f) :
    BoundedMeasurable (fun x ↦ f x ^ 2) := by
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨hf.1.pow_const _, C ^ 2, fun x ↦ by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC x) _⟩

private theorem bounded_sub {f g : (∀ i, X i) → ℝ}
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun x ↦ f x - g x) := by
  obtain ⟨A, hA⟩ := hf.2
  obtain ⟨B, hB⟩ := hg.2
  exact ⟨hf.1.sub hg.1, A + B, fun x ↦ (norm_sub_le _ _).trans (add_le_add (hA x) (hB x))⟩

variable [DecidableEq ι]

private noncomputable def average (s : Finset ι) (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) :=
  ∫ y : ∀ i : s, X i, f (updateFinset x s y) ∂Measure.pi (fun i : s ↦ μ i)

private theorem average_bounded (s : Finset ι) {f : (∀ i, X i) → ℝ}
    (hf : BoundedMeasurable f) : BoundedMeasurable (average μ s f) := by
  obtain ⟨C, hC⟩ := hf.2
  unfold average
  refine ⟨?_, C, fun x ↦ ?_⟩
  · exact ((hf.1.comp (measurable_updateFinset' (s := s))).stronglyMeasurable.integral_prod_right'
      (ν := Measure.pi (fun i : s ↦ μ i))).measurable
  · simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := Measure.pi (fun i : s ↦ μ i)) (.of_forall fun y ↦ hC (updateFinset x s y))

omit [∀ i, IsProbabilityMeasure (μ i)] in
private theorem average_congr {s : Finset ι} (f : (∀ i, X i) → ℝ) {x z : ∀ i, X i}
    (h : ∀ i ∉ s, x i = z i) : average μ s f x = average μ s f z := by
  unfold average
  congr 1
  funext y
  congr 1
  funext i
  by_cases hi : i ∈ s
  · simp [updateFinset_def, hi]
  · simp [updateFinset_def, hi, h i hi]

private theorem average_union {s t : Finset ι} (hst : Disjoint s t)
    {f : (∀ i, X i) → ℝ} (hf : BoundedMeasurable f) (x : ∀ i, X i) :
    average μ (s ∪ t) f x = average μ s (average μ t f) x := by
  let e := MeasurableEquiv.piFinsetUnion X hst
  unfold average
  rw [← (measurePreserving_piFinsetUnion hst μ).integral_comp']
  have hi : Integrable (fun z ↦ f (updateFinset x (s ∪ t) (e z)))
      ((Measure.pi fun i : s ↦ μ i).prod (Measure.pi fun i : t ↦ μ i)) :=
    bounded_integrable hf (measurable_updateFinset.comp e.measurable)
  rw [integral_prod _ hi]
  simp_rw [e, updateFinset_updateFinset hst]
  rfl

private theorem average_univ [Fintype ι] (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    average μ Finset.univ f x = ∫ y, f y ∂Measure.pi μ := by
  let e : (Finset.univ : Finset ι) ≃ ι := Equiv.subtypeUnivEquiv Finset.mem_univ
  unfold average
  rw [← (measurePreserving_piCongrLeft μ e).integral_comp']
  congr 1
  funext y
  congr 1
  funext i
  simp [updateFinset_def, e]
  rfl

private theorem average_empty (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    average μ ∅ f x = f x := by
  simp [average, updateFinset_def]

omit [∀ i, IsProbabilityMeasure (μ i)] in
private theorem average_singleton (f : (∀ i, X i) → ℝ) (i : ι) (x : ∀ i, X i) :
    average μ {i} f x = ∫ z, f (Function.update x i z) ∂μ i := by
  unfold average
  rw [← (measurePreserving_piUnique (fun j : ({i} : Finset ι) ↦ μ j)).symm.integral_comp']
  simp [update_eq_updateFinset]

private noncomputable def partialVariance (s : Finset ι) (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) :=
  average μ s (fun y ↦ f y ^ 2) x - average μ s f x ^ 2

private theorem partialVariance_bounded (s : Finset ι) {f : (∀ i, X i) → ℝ}
    (hf : BoundedMeasurable f) : BoundedMeasurable (partialVariance μ s f) :=
  bounded_sub (average_bounded μ s (bounded_sq hf)) (bounded_sq (average_bounded μ s hf))

private theorem partialVariance_eq_variance (s : Finset ι) {f : (∀ i, X i) → ℝ}
    (hf : BoundedMeasurable f) (x : ∀ i, X i) :
    partialVariance μ s f x =
      variance (fun y ↦ f (updateFinset x s y)) (Measure.pi (fun i : s ↦ μ i)) := by
  obtain ⟨C, hC⟩ := hf.2
  have h : MemLp (fun y ↦ f (updateFinset x s y)) 2 (Measure.pi (fun i : s ↦ μ i)) :=
    MemLp.of_bound (hf.1.comp measurable_updateFinset).aestronglyMeasurable C
      (.of_forall fun y ↦ hC _)
  rw [variance_eq_sub h]
  rfl

private theorem average_sub (s : Finset ι) {f g : (∀ i, X i) → ℝ}
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) (x : ∀ i, X i) :
    average μ s (fun y ↦ f y - g y) x = average μ s f x - average μ s g x :=
  integral_sub (bounded_integrable hf measurable_updateFinset)
    (bounded_integrable hg measurable_updateFinset)

private theorem partialVariance_center (s : Finset ι) {f : (∀ i, X i) → ℝ}
    (hf : BoundedMeasurable f) (x : ∀ i, X i) :
    partialVariance μ s f x = average μ s (fun y ↦ (f y - average μ s f y) ^ 2) x := by
  have hm : AEMeasurable (fun y ↦ f (updateFinset x s y))
      (Measure.pi (fun i : s ↦ μ i)) := (hf.1.comp measurable_updateFinset).aemeasurable
  rw [partialVariance_eq_variance μ s hf, variance_eq_integral hm]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  change (f (updateFinset x s y) - average μ s f x) ^ 2 =
    (f (updateFinset x s y) - average μ s f (updateFinset x s y)) ^ 2
  rw [average_congr μ f (x := updateFinset x s y) (z := x) (fun i hi ↦ by
    simp [updateFinset_def, hi])]

private theorem partialVariance_average_le {s t : Finset ι} (hst : Disjoint s t)
    {f : (∀ i, X i) → ℝ} (hf : BoundedMeasurable f) (x : ∀ i, X i) :
    partialVariance μ s (average μ t f) x ≤ average μ t (partialVariance μ s f) x := by
  let g : (∀ i, X i) → ℝ := fun z ↦ f z - average μ s f z
  have hg : BoundedMeasurable g := bounded_sub hf (average_bounded μ s hf)
  have he (y : ∀ i, X i) :
      average μ t f y - average μ s (average μ t f) y = average μ t g y := by
    rw [show g = (fun z ↦ f z - average μ s f z) from rfl,
      average_sub μ t hf (average_bounded μ s hf),
      ← average_union μ hst hf, ← average_union μ hst.symm hf, Finset.union_comm]
  have hv : partialVariance μ s f = average μ s (fun z ↦ g z ^ 2) :=
    funext (partialVariance_center μ s hf)
  rw [partialVariance_center μ s (average_bounded μ t hf), hv]
  simp_rw [he]
  change average μ s (fun z ↦ average μ t g z ^ 2) x ≤
    average μ t (average μ s (fun z ↦ g z ^ 2)) x
  rw [← average_union μ hst.symm (bounded_sq hg), Finset.union_comm,
    average_union μ hst (bounded_sq hg)]
  apply integral_mono
    (bounded_integrable (bounded_sq (average_bounded μ t hg)) measurable_updateFinset)
    (bounded_integrable (average_bounded μ t (bounded_sq hg)) measurable_updateFinset)
  intro y
  have h := variance_nonneg (fun z ↦ g (updateFinset (updateFinset x s y) t z))
    (Measure.pi (fun i : t ↦ μ i))
  rw [← partialVariance_eq_variance μ t hg] at h
  exact sub_nonneg.mp h

private theorem partialVariance_union {s t : Finset ι} (hst : Disjoint s t)
    {f : (∀ i, X i) → ℝ} (hf : BoundedMeasurable f) (x : ∀ i, X i) :
    partialVariance μ (s ∪ t) f x =
      average μ s (partialVariance μ t f) x + partialVariance μ s (average μ t f) x := by
  unfold partialVariance
  rw [average_union μ hst hf, average_union μ hst (bounded_sq hf),
    average_sub μ s (average_bounded μ t (bounded_sq hf))
      (bounded_sq (average_bounded μ t hf))]
  ring

private theorem average_partialVariance_self (s : Finset ι) (f : (∀ i, X i) → ℝ)
    (x : ∀ i, X i) : average μ s (partialVariance μ s f) x = partialVariance μ s f x := by
  calc
    _ = ∫ _y : ∀ i : s, X i, partialVariance μ s f x ∂Measure.pi (fun i : s ↦ μ i) := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro y
      have hh : ∀ i ∉ s, updateFinset x s y i = x i := by
        intro i hi
        simp [updateFinset_def, hi]
      dsimp only [partialVariance]
      rw [average_congr μ f hh, average_congr μ (fun z ↦ f z ^ 2) hh]
    _ = _ := by simp

private theorem partialVariance_le (s : Finset ι) (f : (∀ i, X i) → ℝ)
    (hf : BoundedMeasurable f) (x : ∀ i, X i) :
    partialVariance μ s f x ≤ ∑ i ∈ s, average μ s (partialVariance μ {i} f) x := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp [partialVariance, average_empty]
  | insert i s hi ih =>
    have hd : Disjoint ({i} : Finset ι) s := Finset.disjoint_singleton_left.mpr hi
    rw [Finset.insert_eq, partialVariance_union μ hd hf, Finset.sum_union hd, Finset.sum_singleton]
    have he : average μ s (partialVariance μ {i} f) x =
        average μ ({i} ∪ s) (partialVariance μ {i} f) x := by
      rw [Finset.union_comm, average_union μ hd.symm (partialVariance_bounded μ {i} hf)]
      have hh : average μ {i} (partialVariance μ {i} f) = partialVariance μ {i} f :=
        funext (average_partialVariance_self μ {i} f)
      rw [hh]
    rw [← he, add_comm]
    refine add_le_add (partialVariance_average_le μ hd hf x) ?_
    simp_rw [average_union μ hd (partialVariance_bounded μ _ hf)]
    change (∫ y : ∀ j : ({i} : Finset ι), X j,
      partialVariance μ s f (updateFinset x {i} y) ∂Measure.pi (fun j : ({i} : Finset ι) ↦ μ j)) ≤
      ∑ j ∈ s, ∫ y : ∀ l : ({i} : Finset ι), X l,
        average μ s (partialVariance μ {j} f) (updateFinset x {i} y)
          ∂Measure.pi (fun l : ({i} : Finset ι) ↦ μ l)
    rw [← integral_finsetSum _ (fun j _ ↦
      bounded_integrable (average_bounded μ s (partialVariance_bounded μ {j} hf))
        measurable_updateFinset)]
    refine integral_mono
      (bounded_integrable (partialVariance_bounded μ s hf) measurable_updateFinset)
      (integrable_finsetSum _ (fun j _ ↦
        bounded_integrable (average_bounded μ s (partialVariance_bounded μ {j} hf))
          measurable_updateFinset)) (fun y ↦ ih (updateFinset x {i} y))

/-- Efron–Stein for a bounded measurable function on a finite product of probability spaces.
For each summand, the variance is over coordinate i, with every other coordinate fixed. -/
theorem variance_pi_le_sum_integral_variance_update [Fintype ι] (f : (∀ i, X i) → ℝ)
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    variance f (Measure.pi μ) ≤
      ∑ i, ∫ x, variance (fun z ↦ f (Function.update x i z)) (μ i) ∂Measure.pi μ := by
  let hb : BoundedMeasurable f := ⟨hf, C, hC⟩
  have hx : Nonempty (∀ i, X i) := ⟨fun i ↦
    Classical.choose (nonempty_of_measure_ne_zero (μ := μ i) (s := Set.univ) (by simp))⟩
  let x := Classical.choice hx
  have h := partialVariance_le μ Finset.univ f hb x
  simp_rw [average_univ μ] at h
  rw [partialVariance, average_univ μ, average_univ μ] at h
  rw [variance_eq_sub (MemLp.of_bound hf.aestronglyMeasurable C (.of_forall hC))]
  refine h.trans_eq (Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (.of_forall fun y ↦ ?_))
  have hi : MemLp (fun z ↦ f (Function.update y i z)) 2 (μ i) :=
    MemLp.of_bound (hf.comp (measurable_update y)).aestronglyMeasurable C (.of_forall fun z ↦ hC _)
  change partialVariance μ {i} f y = variance (fun z ↦ f (Function.update y i z)) (μ i)
  rw [partialVariance, average_singleton μ, average_singleton μ, variance_eq_sub hi]
  rfl

end IntermittentField.Variance
