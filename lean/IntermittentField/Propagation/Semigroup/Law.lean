module

public import IntermittentField.Propagation.Semigroup.Basic
import MatrixChaos.Frozen.identDistrib_mul_brownianSL
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic

/-! # The semigroup law for independent copies of the matrix flow -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open scoped NNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d N r : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Mat d}

private theorem pgsemi_measurable_mul {α : Type*} [MeasurableSpace α] {a b : α → Mat d}
    (ha : Measurable a) (hb : Measurable b) : Measurable (fun x ↦ a x * b x) := by
  change Measurable (fun x i j ↦ ∑ k, a x i k * b x k j)
  exact measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    Finset.measurable_sum _ fun k _ ↦
      ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp ha)).mul
        ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hb))

private theorem pgsemi_product_law (hd : 2 ≤ d)
    (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2)) (u v : ℝ≥0) :
    IdentDistrib (fun ω : Ω × Ω ↦ MatrixChaos.brownianSL hG u ω.1 * MatrixChaos.brownianSL hG v ω.2)
      (MatrixChaos.brownianSL hG (u + v)) (P.prod P) P := by
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hu := (MatrixChaos.brownianSL hG u).measurable
  have hv := (MatrixChaos.brownianSL hG v).measurable
  have hfst : IdentDistrib (fun ω : Ω × Ω ↦ MatrixChaos.brownianSL hG u ω.1)
      (MatrixChaos.brownianSL hG u) (P.prod P) P :=
    ⟨(hu.comp measurable_fst).aemeasurable, hu.aemeasurable,
      (Measure.map_map hu measurable_fst).symm.trans
        (congrArg (Measure.map (MatrixChaos.brownianSL hG u)) measurePreserving_fst.map_eq)⟩
  have hsnd : IdentDistrib (fun ω : Ω × Ω ↦ MatrixChaos.brownianSL hG v ω.2)
      (MatrixChaos.brownianSL hG v) (P.prod P) P :=
    ⟨(hv.comp measurable_snd).aemeasurable, hv.aemeasurable,
      (Measure.map_map hv measurable_snd).symm.trans
        (congrArg (Measure.map (MatrixChaos.brownianSL hG v)) measurePreserving_snd.map_eq)⟩
  exact MatrixChaos.identDistrib_mul_brownianSL hd hG u v hfst hsnd (indepFun_prod hu hv)

/-- Brownian right multiplication on independent copies gives a semigroup on bounded Borel tests. -/
theorem pgsemi_add (hd : 2 ≤ d) (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2))
    (u v : ℝ≥0) {f : (Fin N → Fin r → Mat d) → ℝ} (hf : Measurable f)
    {B : ℝ} (hfB : ∀ V, |f V| ≤ B) :
    pgsemiP hG (u + v) f = pgsemiP hG u (pgsemiP hG v f) := by
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let A (ω : Ω × Ω) := MatrixChaos.brownianSL hG u ω.1 * MatrixChaos.brownianSL hG v ω.2
  let F (ω : Ω) := MatrixChaos.brownianSL hG (u + v) ω
  let μ : Measure (Fin N → Ω) := Measure.pi fun _ ↦ P
  have hmA : Measurable A :=
    pgsemi_measurable_mul ((MatrixChaos.brownianSL hG u).measurable.comp measurable_fst)
      ((MatrixChaos.brownianSL hG v).measurable.comp measurable_snd)
  have hmF : Measurable F := (MatrixChaos.brownianSL hG (u + v)).measurable
  have hlaw : IdentDistrib (fun (ω : Fin N → Ω × Ω) i ↦ A (ω i))
      (fun (ω : Fin N → Ω) i ↦ F (ω i)) (Measure.pi fun _ ↦ P.prod P) μ := by
    refine ⟨(measurable_pi_iff.mpr fun i ↦ hmA.comp (measurable_pi_apply i)).aemeasurable,
      (measurable_pi_iff.mpr fun i ↦ hmF.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
    change (Measure.pi (fun _ : Fin N ↦ P.prod P)).map (fun ω i ↦ A (ω i)) =
      (Measure.pi (fun _ : Fin N ↦ P)).map (fun ω i ↦ F (ω i))
    let : ∀ _ : Fin N, IsProbabilityMeasure ((P.prod P).map A) :=
      fun _ ↦ (Measure.isProbabilityMeasure_map_iff hmA.aemeasurable).2 inferInstance
    let : ∀ _ : Fin N, IsProbabilityMeasure (P.map F) :=
      fun _ ↦ (Measure.isProbabilityMeasure_map_iff hmF.aemeasurable).2 inferInstance
    rw [Measure.pi_map_pi (fun _ ↦ hmA.aemeasurable), Measure.pi_map_pi (fun _ ↦ hmF.aemeasurable)]
    exact congrArg Measure.pi (funext fun _ ↦ (pgsemi_product_law hd hG u v).map_eq)
  funext V
  have ho : Measurable (fun M : Fin N → Mat d ↦ f (fun i j ↦ V i j * M i)) :=
    hf.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      pgsemi_measurable_mul measurable_const (measurable_pi_apply i))
  let g (ω : (Fin N → Ω) × (Fin N → Ω)) :=
    f (fun i j ↦ (V i j * MatrixChaos.brownianSL hG u (ω.1 i)) *
      MatrixChaos.brownianSL hG v (ω.2 i))
  have hg : Measurable g := hf.comp (measurable_pi_iff.mpr fun i ↦
    measurable_pi_iff.mpr fun j ↦
      pgsemi_measurable_mul
        (pgsemi_measurable_mul measurable_const ((MatrixChaos.brownianSL hG u).measurable.comp
          ((measurable_pi_apply i).comp measurable_fst)))
        ((MatrixChaos.brownianSL hG v).measurable.comp ((measurable_pi_apply i).comp measurable_snd)))
  have hgi : Integrable g (μ.prod μ) :=
    Integrable.of_bound hg.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hfB _)
  let e := MeasurableEquiv.arrowProdEquivProdArrow Ω Ω (Fin N)
  have he : MeasurePreserving e (Measure.pi fun _ ↦ P.prod P) (μ.prod μ) :=
    measurePreserving_arrowProdEquivProdArrow Ω Ω (Fin N) (fun _ ↦ P) (fun _ ↦ P)
  have hEq : (fun ω : Fin N → Ω × Ω ↦ f (fun i j ↦ V i j * A (ω i))) = g ∘ e := by
    funext ω
    congr 1
    funext i j
    exact (Matrix.mul_assoc _ _ _).symm
  have h := (hlaw.comp ho).integral_eq.symm
  change pgsemiP hG (u + v) f V =
    ∫ ω : Fin N → Ω, (∫ ω' : Fin N → Ω, g (ω, ω') ∂μ) ∂μ
  refine h.trans ?_
  simp only [Function.comp_apply]
  rw [hEq]
  exact (he.integral_comp' g).trans (integral_prod g hgi)

end IntermittentField
