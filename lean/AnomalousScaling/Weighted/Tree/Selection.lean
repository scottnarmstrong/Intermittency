module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import AnomalousScaling.Weighted.TreeBottom.CondHolder

/-!
# Selectors in a conditional expectation

In (08:597), each branch selects one child index using information in the parent's
outside σ-algebra. The corresponding conditional expectation selects the same index.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Weighted

variable {Ω ι : Type*} {m g : MeasurableSpace Ω} {μ : @Measure Ω m}

/-- A countable measurable choice of summand can be made before or after conditioning. -/
theorem tree_condLExp_select [Countable ι] [IsFiniteMeasure μ] (hg : g ≤ m)
    {I : Ω → ι} (hI : ∀ i, MeasurableSet[g] {ω | I ω = i})
    {F : ι → Ω → ℝ≥0∞} (hF : ∀ i, AEMeasurable (F i) μ) :
    ∀ᵐ ω ∂μ, μ⁻[fun η ↦ F (I η) η | g] ω = μ⁻[F (I ω) | g] ω := by
  classical
  let A (i : ι) : Set Ω := {ω | I ω = i}
  let Z := fun η ↦ F (I η) η
  have hZ : AEMeasurable Z μ := by
    let W := fun η ↦ (hF (I η)).mk (F (I η)) η
    have hW : Measurable[m] W := by
      intro s hs
      have e : W ⁻¹' s = ⋃ i, A i ∩ (hF i).mk (F i) ⁻¹' s := by
        ext η
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, A, Set.mem_ofPred_eq, W]
        exact ⟨fun h ↦ ⟨I η, rfl, h⟩, fun ⟨i, e, h⟩ ↦ e.symm ▸ h⟩
      rw [e]
      exact MeasurableSet.iUnion fun i ↦ (hg _ (hI i)).inter ((hF i).measurable_mk hs)
    refine ⟨W, hW, ?_⟩
    filter_upwards [ae_all_iff.2 fun i ↦ (hF i).ae_eq_mk] with η he
    exact he (I η)
  have he (i : ι) : ∀ᵐ ω ∂μ, I ω = i → μ⁻[Z | g] ω = μ⁻[F i | g] ω := by
    let J := (A i).indicator (fun _ ↦ (1 : ℝ≥0∞))
    have hJ : Measurable[g] J := measurable_const.indicator (hI i)
    have hpoint : (fun η ↦ J η * Z η) = fun η ↦ J η * F i η := by
      funext η
      by_cases h : I η = i
      · simp only [Z, h]
      · simp only [J, Set.indicator_of_notMem (show η ∉ A i from h), zero_mul]
    have h₁ := wtCondLExp_mul_of_measurable hg hJ hZ
    have h₂ := wtCondLExp_mul_of_measurable hg hJ (hF i)
    rw [hpoint] at h₁
    filter_upwards [h₁, h₂] with ω h₁ h₂ hi
    have hh : J ω = 1 := Set.indicator_of_mem (show ω ∈ A i from hi) _
    simpa only [hh, one_mul] using h₁.symm.trans h₂
  filter_upwards [ae_all_iff.2 he] with ω hw
  exact hw (I ω) rfl

end AnomalousScaling.Weighted
