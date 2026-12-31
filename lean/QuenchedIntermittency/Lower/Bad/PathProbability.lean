module

public import QuenchedIntermittency.Lower.Bad.Counting
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! # Path probabilities under joint resampling

Cylinder sets in the original coordinate have the same outer measure as
their events under the original law. For the independent copies, measurable
hulls of the failure events suffice for the counting bound.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal MeasureTheory

namespace QuenchedIntermittency

private theorem qilowB_measure_fst_cylinder {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] (μ : Measure (Ω × Y)) [IsFiniteMeasure μ] (S : Set Ω) :
    μ.fst S = μ (Prod.fst ⁻¹' S) := by
  let A := toMeasurable μ (Prod.fst ⁻¹' S)
  have hA := measurableSet_toMeasurable μ (Prod.fst ⁻¹' S)
  let f (x : Ω) := μ.condKernel x (Prod.mk x ⁻¹' A)
  have hf : Measurable f := Kernel.measurable_kernel_prodMk_left hA
  have hsub : S ⊆ {x | 1 ≤ f x} := by
    intro x hx
    have hc : Prod.mk x ⁻¹' A = univ := eq_univ_of_forall fun y ↦
      subset_toMeasurable μ (Prod.fst ⁻¹' S) hx
    change 1 ≤ μ.condKernel x (Prod.mk x ⁻¹' A)
    rw [hc, measure_univ]
  refine le_antisymm ((measure_mono hsub).trans ?_)
    (Measure.le_map_apply measurable_fst.aemeasurable S)
  calc
    μ.fst {x | 1 ≤ f x} ≤ ∫⁻ x, f x ∂μ.fst := by
      rw [← lintegral_indicator_one (measurableSet_le measurable_const hf)]
      apply lintegral_mono
      intro x
      by_cases hx : 1 ≤ f x
      · rw [indicator_of_mem (show x ∈ {y | 1 ≤ f y} from hx)]
        exact hx
      · simp only [indicator_of_notMem (show x ∉ {y | 1 ≤ f y} from hx), zero_le]
    _ = μ A := by rw [← Measure.compProd_apply hA, Measure.disintegrate]
    _ = μ (Prod.fst ⁻¹' S) := measure_toMeasurable _

/-- Apply the counting estimate to tests on the independent copies and
evaluate the resulting event in the original marginal. -/
theorem qilowB_bad_marginal_of_tests {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] {T : ℕ} (P : Measure Ω) (μ : Measure (Ω × (Fin T → Ω))) [IsProbabilityMeasure μ]
    (hfst : μ.fst = P) (hind : iIndepFun (fun t q ↦ q.2 t) μ)
    (hsnd : ∀ t, μ.map (fun q ↦ q.2 t) = P)
    (A B E G : Fin T → Set Ω)
    (hA : P {ω | T < 20 * (Finset.univ.filter fun t ↦ ω ∈ A t).card} ≤ (1 / 9) ^ T)
    (hB : P {ω | T < 20 * (Finset.univ.filter fun t ↦ ω ∈ B t).card} ≤ (1 / 9) ^ T)
    (hE : ∀ t, P (E t) ≤ 1 / 100)
    (hG : ∀ᵐ q ∂μ, ∀ t, q.1 ∉ A t → q.1 ∉ B t → q.2 t ∉ E t → q.1 ∈ G t) :
    P {ω | 10 * (Finset.univ.filter fun t ↦ ω ∈ G t).card < T} ≤ 3 * (1 / 9) ^ T := by
  let F (t : Fin T) := (fun q : Ω × (Fin T → Ω) ↦ q.2 t) ⁻¹' toMeasurable P (E t)
  have hm (t : Fin T) : Measurable (fun q : Ω × (Fin T → Ω) ↦ q.2 t) :=
    (measurable_pi_apply t).comp measurable_snd
  have hFm (t : Fin T) : MeasurableSet (F t) := (measurableSet_toMeasurable _ _).preimage (hm t)
  have hFi : iIndepSet F μ :=
    (iIndepSet_iff_iIndep _ _).2 (iIndep_of_iIndep_of_le
      ((iIndepFun_iff_iIndep _ _ _).1 hind) fun t ↦
        MeasurableSpace.generateFrom_le fun s hs ↦ by
          obtain rfl := Set.mem_singleton_iff.1 hs
          exact ⟨toMeasurable P (E t), measurableSet_toMeasurable _ _, rfl⟩)
  have hFs (t : Fin T) : μ (F t) ≤ 1 / 100 := by
    change μ ((fun q ↦ q.2 t) ⁻¹' toMeasurable P (E t)) ≤ _
    rw [← Measure.map_apply (hm t) (measurableSet_toMeasurable _ _), hsnd t, measure_toMeasurable]
    exact hE t
  have hproj (S : Set Ω) : μ (Prod.fst ⁻¹' S) = P S :=
    (qilowB_measure_fst_cylinder μ S).symm.trans (congrArg (· S) hfst)
  rw [← hproj]
  refine qilowB_bad_of_cells (fun t ↦ Prod.fst ⁻¹' A t) (fun t ↦ Prod.fst ⁻¹' B t)
    F (fun t ↦ Prod.fst ⁻¹' G t) hFm hFi hFs ?_ ?_ ?_
  · change μ (Prod.fst ⁻¹' {ω | T < 20 * (Finset.univ.filter fun t ↦ ω ∈ A t).card}) ≤ _
    rwa [hproj]
  · change μ (Prod.fst ⁻¹' {ω | T < 20 * (Finset.univ.filter fun t ↦ ω ∈ B t).card}) ≤ _
    rwa [hproj]
  · filter_upwards [hG] with q H t ha hb he
    exact H t ha hb fun h ↦ he (subset_toMeasurable _ _ h)

end QuenchedIntermittency
