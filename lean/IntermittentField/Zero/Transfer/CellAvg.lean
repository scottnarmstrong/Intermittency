module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Cell averages as integrals against a uniform product measure

For a finite set `I` of lattice points, `cellAvg I` is the average over `I`; the average over `I` of
the integrals of `f y` equals the integral of `f` on `uniformOn I ⊗ μ`. This is the form in which
the limit statements of §1 are transferred (09:6, "the averages in (e.lln.limit)").
-/

public section

open MeasureTheory ProbabilityTheory AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The uniform measure on a finite set is the average of the Dirac masses at its points. -/
private lemma uniformOn_eq_sum_dirac {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable ι] (I : Set ι) (hI : I.Finite) :
    uniformOn I = ∑ y ∈ hI.toFinset, ((hI.toFinset.card : ℝ≥0∞)⁻¹) • Measure.dirac y := by
  classical
  refine Measure.ext_of_singleton fun a ↦ ?_
  have hm : MeasurableSet I := hI.measurableSet
  rw [uniformOn, cond_apply hm, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton a), smul_eq_mul]
  rw [← Finset.mul_sum, Measure.count_apply_finite I hI, mul_comm]
  have hs : ∑ i ∈ hI.toFinset, ({a} : Set ι).indicator (1 : ι → ℝ≥0∞) i
      = if a ∈ I then 1 else 0 := by
    simp only [Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
    rw [Finset.sum_ite_eq' hI.toFinset a]
    simp
  rw [hs]
  by_cases ha : a ∈ I
  · have h1 : I ∩ {a} = {a} := by simpa using ha
    simp [h1, ha]
  · have h1 : I ∩ {a} = ∅ := by simpa using ha
    simp [h1, ha]

private lemma sfinite_finsetSum_prod {α ι : Type*} [MeasurableSpace α] (m : ι → Measure α)
    [∀ i, SFinite (m i)] (μ : Measure Ω) [SFinite μ] (T : Finset ι) :
    SFinite (∑ i ∈ T, m i) ∧ (∑ i ∈ T, m i).prod μ = ∑ i ∈ T, (m i).prod μ := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨by simp; infer_instance, by simp⟩
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Finset.sum_insert ha]
    exact ⟨inferInstance, by rw [Measure.add_prod, h2, Finset.sum_insert ha]⟩

/-- **Cell averages as integrals** (Z.zlim3): for a finite `I`, the average over `y ∈ I` of
`∫ f y dμ` is the integral of `f` against `uniformOn I ⊗ μ`, and the cell average commutes with
the integral. -/
theorem zlim_cellAvg_eq_integral (μ : Measure Ω) [SFinite μ] (I : Set (Fin d → ℤ))
    (hI : I.Finite) (f : (Fin d → ℤ) → Ω → ℝ) (hf : ∀ y ∈ I, Integrable (f y) μ) :
    ∫ ω, cellAvg I (fun y ↦ f y ω) ∂μ = ∫ p, f p.1 p.2 ∂((uniformOn I).prod μ) := by
  classical
  set T := hI.toFinset with hT
  have hprod : (uniformOn I).prod μ
      = ∑ y ∈ T, ((T.card : ℝ≥0∞)⁻¹) • Measure.map (Prod.mk y) μ := by
    rw [uniformOn_eq_sum_dirac I hI, (sfinite_finsetSum_prod _ μ T).2]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Measure.prod_smul_left, Measure.dirac_prod]
  have hint : ∀ y ∈ T, Integrable (fun p : (Fin d → ℤ) × Ω ↦ f p.1 p.2)
      (((T.card : ℝ≥0∞)⁻¹) • Measure.map (Prod.mk y) μ) := fun y hy ↦ by
    have hy' : y ∈ I := hI.mem_toFinset.1 hy
    refine Integrable.smul_measure ?_
      (ENNReal.inv_ne_top.2 (by simpa using Finset.card_ne_zero_of_mem hy))
    exact ((measurableEmbedding_prodMk_left y).integrable_map_iff).2 (hf y hy')
  have hcard : (Nat.card I : ℝ) = T.card := by
    rw [Nat.card_eq_card_finite_toFinset hI]
  rw [hprod, integral_finsetSum_measure hint]
  have hcell : ∀ ω, cellAvg I (fun y ↦ f y ω) = (∑ y ∈ T, f y ω) / T.card := fun ω ↦ by
    have := hI.fintype
    rw [cellAvg, hcard, finsum_eq_sum_of_fintype]
    congr 1
    exact (Finset.sum_subtype T (fun x ↦ by simp [hT]) fun y ↦ f y ω).symm
  simp_rw [hcell]
  rw [integral_div, integral_finsetSum _ fun y hy ↦ hf y (hI.mem_toFinset.1 hy), Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [integral_smul_measure, (measurableEmbedding_prodMk_left y).integral_map]
  simp [div_eq_inv_mul]

end IntermittentField
