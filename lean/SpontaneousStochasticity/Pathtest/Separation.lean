module

public import SpontaneousStochasticity.Pathtest.Density
public import SpontaneousStochasticity.Pathtest.Laplace
import MarkovProcess
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

/-! # The countable family of path tests determines path laws -/

public section

namespace SpontaneousStochasticity.Pathtest

open Homogenization MarkovProcess MeasureTheory Set ProbabilityTheory
open scoped BoundedContinuousFunction ZeroAtInfty NNReal

variable {d : ℕ}

private theorem pathTest_gaps {k : ℕ} (u : Fin k → ℝ≥0) (hu : Monotone u) :
    ∃ s : Fin k → ℝ, s ∈ Ici 0 ∧ ∀ i, pathTestTime s i = u i := by
  let a (n : ℕ) : ℝ := if h : n < k then (u ⟨n, h⟩ : ℝ) else 0
  let b (n : ℕ) : ℝ := if n = 0 then 0 else a (n - 1)
  have ha (i : Fin k) : a i = (u i : ℝ) := dite_eq_left i.isLt
  have hb (n : ℕ) : b (n + 1) = a n := by simp [b]
  let s (i : Fin k) := b (i + 1 : ℕ) - b i
  have hs : s ∈ Ici 0 := by
    intro i
    change 0 ≤ b (i.val + 1) - b i.val
    rw [hb, ha, sub_nonneg]
    rcases Nat.eq_zero_or_pos i.val with hi | hi
    · simp [b, hi]
    · have hp : i.val - 1 < k := (Nat.sub_le ..).trans_lt i.isLt
      have hprev : (⟨i.val - 1, hp⟩ : Fin k) ≤ i := Nat.sub_le ..
      simpa only [b, ite_eq_right hi.ne', a, dite_eq_left hp, NNReal.coe_le_coe] using hu hprev
  refine ⟨s, hs, fun i ↦ ?_⟩
  have hsum : ∑ j ∈ Finset.univ.filter (· ≤ i), s j =
      ∑ n ∈ Finset.range (i.val + 1), (b (n + 1) - b n) := by
    apply Finset.sum_bij (fun j _ ↦ j.val)
    · intro j hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
    · intro j _ j' _ h
      exact Fin.ext h
    · intro n hn
      have hni := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      exact ⟨⟨n, hni.trans_lt i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni⟩, rfl⟩
    · intro j _
      rfl
  change Real.toNNReal (∑ j ∈ Finset.univ.filter (· ≤ i), s j) = u i
  rw [hsum, Finset.sum_range_sub, hb, ha]
  simp [b]

private theorem pathTest_eval_map_eq (Q₁ Q₂ : PathLaw d) (I : Finset ℝ≥0)
    (h : ∀ (k : ℕ+) (s : Fin k → ℝ), s ∈ Ici 0 → ∀ f : Fin k → Vec d →ᵇ ℝ,
      (∫ w, pathTestProduct f w s ∂Q₁.toMeasure) =
      ∫ w, pathTestProduct f w s ∂Q₂.toMeasure) :
    Q₁.toMeasure.map (ContinuousPath.finsetEvaluation I) =
      Q₂.toMeasure.map (ContinuousPath.finsetEvaluation I) := by
  classical
  let E := ContinuousPath.finsetEvaluation (alpha := Vec d) I
  have hE : Measurable E := Measurable.of_eval fun i ↦
    ContinuousPath.measurable_coordinateProcess (i : ℝ≥0)
  let A (Q : PathLaw d) := Q.toMeasure.map (fun w ↦ (E w, ()))
  have hA (Q : PathLaw d) : IsFiniteMeasure (A Q) := Measure.isFiniteMeasure_map _ _
  have hobs (f : I → Vec d →ᵇ ℝ) :
      (∫ w, ∏ i : I, f i (E w i) ∂Q₁.toMeasure) =
        ∫ w, ∏ i : I, f i (E w i) ∂Q₂.toMeasure := by
    by_cases hI : I.Nonempty
    · let k : ℕ+ := ⟨I.card, Finset.card_pos.mpr hI⟩
      let e : Fin k ≃o I := I.orderIsoOfFin rfl
      obtain ⟨s, hs, ht⟩ := pathTest_gaps (fun i ↦ (e i : ℝ≥0))
        (fun _ _ hij ↦ e.monotone hij)
      have hr (w : ContinuousPath (Vec d)) :
          pathTestProduct (fun i ↦ f (e i)) w s = ∏ i : I, f i (E w i) := by
        unfold pathTestProduct
        simp_rw [ht]
        exact e.toEquiv.prod_comp (fun i ↦ f i (E w i))
      simpa only [hr] using h k s hs (fun i ↦ f (e i))
    · have he : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
      subst I
      simp
  have hmap : A Q₁ = A Q₂ := by
    let := hA Q₁
    let := hA Q₂
    apply Measure.ext_of_integral_prod_mul_boundedContinuousFunction
    intro f g
    have hc : Continuous (fun p : (I → Vec d) × Unit ↦
        (∏ i : I, f i (p.1 i)) * g p.2) :=
      (continuous_finsetProd _ fun i _ ↦ (f i).continuous.comp
        ((continuous_apply i).comp continuous_fst)).mul (g.continuous.comp continuous_snd)
    change (∫ p, _ ∂Q₁.toMeasure.map (fun w ↦ (E w, ()))) =
      ∫ p, _ ∂Q₂.toMeasure.map (fun w ↦ (E w, ()))
    rw [integral_map (hE.prodMk measurable_const).aemeasurable hc.aestronglyMeasurable,
      integral_map (hE.prodMk measurable_const).aemeasurable hc.aestronglyMeasurable]
    simp only [integral_mul_const, hobs f]
  have hfst := congrArg (Measure.map Prod.fst) hmap
  simpa only [A, Measure.map_map measurable_fst (hE.prodMk measurable_const), Function.comp_def]
    using hfst

/-- The family indexed by positive lengths, positive integer discounts and tuples
from the chosen countable set has a countable index type. -/
theorem countable_pathTestIndex (V : Set C₀(Vec d, ℝ)) (hV : V.Countable) :
    Countable (Σ k : ℕ+, (Fin k → ℕ+) × (Fin k → V)) := by
  let : Countable V := hV
  infer_instance

/-- Two laws agreeing on the positive-integer tests with data from the chosen
dense family agree on all Borel events on continuous-path space. -/
theorem pathLaw_eq_of_pathTests (V : Set C₀(Vec d, ℝ)) (hV : Dense V) (Q₁ Q₂ : PathLaw d)
    (h : ∀ (k : ℕ+) (n : Fin k → ℕ+) (g : Fin k → V),
      (∫ w, pathTest (fun i ↦ ((n i : ℕ) : ℝ)) (fun i ↦ (g i).1.toBCF) w ∂Q₁.toMeasure) =
      ∫ w, pathTest (fun i ↦ ((n i : ℕ) : ℝ)) (fun i ↦ (g i).1.toBCF) w ∂Q₂.toMeasure) :
    Q₁ = Q₂ := by
  let K (Q : PathLaw d) := Kernel.const Unit Q.toMeasure
  have hk : K Q₁ = K Q₂ := by
    apply Kernel.eq_of_map_denseFiniteEvaluation_eq
    intro I
    have hm : Measurable (ContinuousPath.finsetEvaluation (alpha := Vec d)
        (SubMarkovKernelSemigroup.denseTimePhysicalSet I)) :=
      Measurable.of_eval fun i ↦ ContinuousPath.measurable_coordinateProcess (i : ℝ≥0)
    simp only [K, Kernel.map_const _ hm]
    congr 1
    apply pathTest_eval_map_eq
    intro k s hs f
    apply pathTest_observation_eq_of_dense Q₁ Q₂ s V hV _ f
    intro g hg
    exact pathTest_observation_eq_of_integer_tests Q₁ Q₂ k (fun i ↦ (g i).toBCF)
      (fun n ↦ h k n fun i ↦ ⟨g i, hg i⟩) s hs
  exact Subtype.ext (congrArg (fun κ : Kernel Unit (ContinuousPath (Vec d)) ↦ κ ()) hk)

end SpontaneousStochasticity.Pathtest
