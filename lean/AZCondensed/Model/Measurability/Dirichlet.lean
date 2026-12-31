module

public import AZCondensed.Frozen.eq_solution_iff
public import AZCondensed.Frozen.Defs.solutionGrad
import Homogenization.Ambient.CoefficientFieldHilbert
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Measurability of Dirichlet solutions with continuous coefficients

The graph of the solution map is closed on the compact-domain coefficient
parameter space. Uniqueness and the measurable embedding theorem yield
measurability of its inverse projection.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open scoped ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open Filter Topology

namespace AZCondensed.Model

noncomputable section

variable {d : ℕ} {U : Set (Vec d)}

private abbrev Fields (U : Set (Vec d)) := C(closure U, Fin d → Fin d → ℝ)

private def extendClosed (b : Fields U) : Vec d → Fin d → Fin d → ℝ := by
  classical
  exact fun x ↦ if hx : x ∈ closure U then b ⟨x, hx⟩ else 0

private theorem measurable_extendClosed (b : Fields U) : Measurable (extendClosed b) := by
  classical
  exact Measurable.dite (s := closure U) (f := fun x ↦ b x)
    b.continuous.measurable measurable_const isClosed_closure.measurableSet

private def fieldOperator : (Fin d → Fin d → ℝ) →L[ℝ] (HilbertVec d →L[ℝ] HilbertVec d) :=
  ⟨matToHilbertOperatorLinear d, (matToHilbertOperatorLinear d).continuous_of_finiteDimensional⟩

private def fieldAction [CompactSpace (closure U)] (b : Fields U) :
    PointwiseHilbertVecOperatorField U where
  field := fun x ↦ fieldOperator (extendClosed b x)
  measurable_field := fieldOperator.continuous.measurable.comp (measurable_extendClosed b)
  opNormBound := ‖fieldOperator (d := d)‖ * ‖b‖
  opNormBound_nonneg := mul_nonneg (norm_nonneg (fieldOperator (d := d))) (norm_nonneg b)
  le_opNormBound := by
    intro x
    classical
    refine (fieldOperator.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    by_cases hx : x ∈ closure U
    · simpa only [extendClosed, dite_eq_left hx] using b.norm_coe_le_norm ⟨x, hx⟩
    · simp only [extendClosed, dite_eq_right hx, norm_zero]
      exact norm_nonneg _

private def fieldActionL [CompactSpace (closure U)] :
    Fields U →L[ℝ] (HilbertVectorL2 U →L[ℝ] HilbertVectorL2 U) := by
  let T (b : Fields U) := (fieldAction b).toContinuousLinearMap
  have h : ∀ b F, T b F =ᵐ[volumeMeasureOn U] fun x ↦ fieldOperator (extendClosed b x) (F x) :=
    fun b F ↦ by
      have h := (fieldAction b).coeFn_toContinuousLinearMap F
      filter_upwards [h] with x hx
      exact hx
  let L : Fields U →ₗ[ℝ] (HilbertVectorL2 U →L[ℝ] HilbertVectorL2 U) :=
    { toFun := T
      map_add' := by
        intro b c
        ext1 F
        apply Lp.ext
        filter_upwards [h (b + c) F, h b F, h c F, Lp.coeFn_add (T b F) (T c F)] with x hbc hb hc hadd
        change T (b + c) F x = _ at hbc
        change (T b F + T c F) x = _ at hadd
        change T (b + c) F x = (T b F + T c F) x
        rw [hbc, hadd, Pi.add_apply, hb, hc, show extendClosed (b + c) x = extendClosed b x + extendClosed c x by
          classical
          by_cases hx : x ∈ closure U <;> simp [extendClosed, hx], map_add, add_apply]
      map_smul' := by
        intro c b
        ext1 F
        apply Lp.ext
        filter_upwards [h (c • b) F, h b F, Lp.coeFn_smul c (T b F)] with x hcb hb hsmul
        change T (c • b) F x = _ at hcb
        change (c • T b F) x = _ at hsmul
        change T (c • b) F x = (c • T b F) x
        rw [hcb, hsmul, Pi.smul_apply, hb, show extendClosed (c • b) x = c • extendClosed b x by
          classical
          by_cases hx : x ∈ closure U <;> simp [extendClosed, hx], map_smul,
          smul_apply] }
  refine L.mkContinuous ‖fieldOperator (d := d)‖ fun b ↦ ?_
  have hnon := (fieldAction b).opNormBound_nonneg
  exact ContinuousLinearMap.opNorm_le_bound (T b) hnon (fieldAction b).norm_apply_le

private theorem fieldActionL_apply [CompactSpace (closure U)] (b : Fields U) :
    fieldActionL b = (fieldAction b).toContinuousLinearMap := by rfl

private theorem extendClosed_elliptic [CompactSpace (closure U)] (hU : IsOpen U)
    {ν : ℝ} (hν : 0 < ν) (b : Fields U)
    (hb : ∀ x : closure U, symmPart (Matrix.of (b x)) = ν • (1 : Mat d)) :
    IsUniformlyElliptic U (extendClosed b) := by
  refine ⟨fun i j ↦ ?_, ν, hν, ?_⟩
  · have hm := (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_extendClosed b))
    refine memLp_top_of_bound hm.aestronglyMeasurable ‖b‖ ?_
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    have hx' : x ∈ closure U := subset_closure hx
    rw [extendClosed, dite_eq_left hx']
    exact ((norm_le_pi_norm (b ⟨x, hx'⟩ i) j).trans (norm_le_pi_norm (b ⟨x, hx'⟩) i)).trans
      (b.norm_coe_le_norm _)
  · filter_upwards [ae_restrict_mem hU.measurableSet] with x hx ζ
    rw [extendClosed, dite_eq_left (subset_closure hx)]
    change ν * vecNormSq ζ ≤ vecDot ζ (matVecMul (Matrix.of (b ⟨x, subset_closure hx⟩)) ζ)
    rw [← vecDot_matVecMul_symmPart, hb, smul_matVecMul, vecDot_smul_right]
    change ν * vecNormSq ζ ≤ ν * vecDot ζ ((1 : Mat d).mulVec ζ)
    rw [Matrix.one_mulVec]
    rfl

private theorem weakSolution_iff_fieldAction [CompactSpace (closure U)]
    [IsFiniteMeasure (volumeMeasureOn U)] (b : Fields U) (ξ : Vec d) (w : ZeroTraceSobolev U) :
    IsWeakSolution U (extendClosed b) ξ 0 w ↔
      ∀ v : ZeroTraceSobolev U, inner ℝ
        (fieldActionL b (Lp.const 2 (volumeMeasureOn U) (HilbertVec.ofVec ξ) +
          ZeroTraceSobolev.gradient w)) (ZeroTraceSobolev.gradient v) = 0 := by
  let D := ZeroTraceSobolev.gradient (U := U)
  let X := Lp.const 2 (volumeMeasureOn U) (HilbertVec.ofVec ξ)
  have he (v : ZeroTraceSobolev U) : inner ℝ (fieldActionL b (X + D w)) (D v) =
      ∫ x in U, vecDot (matVecMul (extendClosed b x)
        (ξ + hilbertVectorL2ToVectorL2 (D w) x)) (hilbertVectorL2ToVectorL2 (D v) x) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    have hT : fieldActionL b (X + D w) =ᵐ[volumeMeasureOn U] fun x ↦
        fieldOperator (extendClosed b x) ((X + D w) x) := by
      rw [fieldActionL_apply]
      exact (fieldAction b).coeFn_toContinuousLinearMap (X + D w)
    filter_upwards [hT, Lp.coeFn_add X (D w), Lp.coeFn_const (p := 2)
      (μ := volumeMeasureOn U) (HilbertVec.ofVec ξ),
      coeFn_hilbertVectorL2ToVectorL2 (D w), coeFn_hilbertVectorL2ToVectorL2 (D v)]
      with x ht hadd hξ hw hv
    change fieldActionL b (X + D w) x = fieldOperator (extendClosed b x) ((X + D w) x) at ht
    change (X + D w) x = X x + D w x at hadd
    rw [ht, hadd, show X x = HilbertVec.ofVec ξ from hξ, hw, hv]
    change inner ℝ (HilbertVec.applyMat (Matrix.of (extendClosed b x)) _) _ =
      vecDot (matVecMul (Matrix.of (extendClosed b x)) (ξ + (D w x).toVec)) (D v x).toVec
    rw [HilbertVec.applyMat_apply, HilbertVec.inner_def, HilbertVec.toVec_ofVec]
    rfl
  have hz (v : ZeroTraceSobolev U) : (∫ x in U, vecDot ((0 : VectorL2 U) x)
      (hilbertVectorL2ToVectorL2 (D v) x)) = 0 := by
    rw [← integral_zero (μ := volume.restrict U) (α := Vec d) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_zero (E := Vec d) (p := 2) (μ := volumeMeasureOn U)] with x hx
    rw [hx, Pi.zero_apply, vecDot_zero_left]
  constructor
  · intro h v
    exact (he v).trans ((h v).trans (by rw [hz, neg_zero]))
  · intro h v
    exact (he v).symm.trans ((h v).trans (by rw [hz, neg_zero]))

private theorem isClosed_solutionGraph [CompactSpace (closure U)]
    [IsFiniteMeasure (volumeMeasureOn U)] (ν : ℝ) :
    IsClosed {p : (Fields U × Vec d) × ZeroTraceSobolev U |
      (∀ x : closure U, symmPart (Matrix.of (p.1.1 x)) = ν • (1 : Mat d)) ∧
        IsWeakSolution U (extendClosed p.1.1) p.1.2 0 p.2} := by
  simp_rw [weakSolution_iff_fieldAction]
  rw [Set.ofPred_and]
  apply IsClosed.inter
  · rw [Set.ofPred_forall]
    refine isClosed_iInter fun x ↦ isClosed_eq ?_ continuous_const
    have h : Continuous (fun p : (Fields U × Vec d) × ZeroTraceSobolev U ↦ Matrix.of (p.1.1 x)) :=
      (continuous_eval_const x).comp (continuous_fst.comp continuous_fst)
    rw [show (fun p : (Fields U × Vec d) × ZeroTraceSobolev U ↦ symmPart (Matrix.of (p.1.1 x))) =
      fun p ↦ (1 / 2 : ℝ) • (Matrix.of (p.1.1 x) + (Matrix.of (p.1.1 x)).transpose) from
        funext fun p ↦ symmPart_eq_smul_add_transpose _]
    have hC : Continuous (fun _ : (Fields U × Vec d) × ZeroTraceSobolev U ↦ (1 / 2 : ℝ)) := continuous_const
    exact hC.smul (h.add h.matrix_transpose)
  · rw [Set.ofPred_forall]
    refine isClosed_iInter fun v ↦ isClosed_eq ?_ continuous_const
    have hT : Continuous (fun p : (Fields U × Vec d) × ZeroTraceSobolev U ↦ fieldActionL p.1.1) :=
      fieldActionL.continuous.comp (continuous_fst.comp continuous_fst)
    have hX : Continuous (fun p : (Fields U × Vec d) × ZeroTraceSobolev U ↦
        Lp.const 2 (volumeMeasureOn U) (HilbertVec.ofVec p.1.2)) :=
      (Lp.constL 2 (volumeMeasureOn U) ℝ).continuous.comp
        ((HilbertVec.continuousLinearEquivVec d).symm.continuous.comp
          (continuous_snd.comp continuous_fst))
    have hD : Continuous (fun p : (Fields U × Vec d) × ZeroTraceSobolev U ↦
        ZeroTraceSobolev.gradient p.2) := ZeroTraceSobolev.gradient.continuous.comp continuous_snd
    exact (hT.clm_apply (hX.add hD)).inner continuous_const

/-- The zero-trace Dirichlet correction is measurable along a pointwise measurable
family of samplewise continuous fields with a common scalar symmetric part,
also for a measurable affine slope. -/
theorem stronglyMeasurable_solutionZeroTrace_continuous [NeZero d] {Ω : Type*}
    [MeasurableSpace Ω] {ν : ℝ} (hν : 0 < ν)
    (hU : IsOpen U ∧ Bornology.IsBounded U) (a : Ω → CoeffField d)
    (hc : ∀ ω, Continuous (a ω)) (hs : ∀ ω x, symmPart (a ω x) = ν • (1 : Mat d))
    (hm : ∀ x ∈ closure U, Measurable (fun ω ↦ a ω x))
    (he : ∀ ω, IsUniformlyElliptic U (a ω)) (ξ : Ω → Vec d) (hξ : Measurable ξ) :
    StronglyMeasurable (fun ω ↦ solutionZeroTrace U hU (a ω) (he ω) (ξ ω) 0) := by
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.1 hU.2.isCompact_closure
  have : IsFiniteMeasure (volumeMeasureOn U) := isFiniteMeasure_restrict.2 hU.2.measure_lt_top.ne
  borelize (ZeroTraceSobolev U)
  let G := {p : (Fields U × Vec d) × ZeroTraceSobolev U |
    (∀ x : closure U, symmPart (Matrix.of (p.1.1 x)) = ν • (1 : Mat d)) ∧
      IsWeakSolution U (extendClosed p.1.1) p.1.2 0 p.2}
  have hG : IsClosed G := isClosed_solutionGraph ν
  have hinj : Set.InjOn (Prod.fst : (Fields U × Vec d) × ZeroTraceSobolev U → Fields U × Vec d) G := by
    rintro ⟨⟨b, q⟩, w⟩ ⟨hb, hw⟩ ⟨⟨c, r⟩, v⟩ ⟨hc', hv⟩ heq
    have hbc : b = c := congrArg Prod.fst heq
    have hqr : q = r := congrArg Prod.snd heq
    subst c
    subst r
    have hEll := extendClosed_elliptic hU.1 hν b hb
    exact Prod.ext rfl (((eq_solution_iff U hU _ hEll q 0 w).2 hw).trans
      ((eq_solution_iff U hU _ hEll q 0 v).2 hv).symm)
  have hEmb := ContinuousOn.measurableEmbedding hG.measurableSet continuous_fst.continuousOn hinj
  let b (ω : Ω) : Fields U :=
    ⟨fun x ↦ a ω x, (hc ω).comp continuous_subtype_val⟩
  have hb : Measurable b := ContinuousMap.measurable_iff_eval.2 fun x ↦ hm x x.property
  let w (ω : Ω) := solutionZeroTrace U hU (a ω) (he ω) (ξ ω) 0
  have hw (ω : Ω) : IsWeakSolution U (extendClosed (b ω)) (ξ ω) 0 (w ω) := by
    intro v
    rw [← (eq_solution_iff U hU _ (he ω) (ξ ω) 0 (w ω)).1 rfl v]
    apply setIntegral_congr_fun hU.1.measurableSet
    intro x hx
    simp only [extendClosed, dite_eq_left (subset_closure hx), b]
    rfl
  let s (ω : Ω) : G := ⟨((b ω, ξ ω), w ω), fun x ↦ hs ω x, hw ω⟩
  have hm' : Measurable s := hEmb.measurable_comp_iff.1 (hb.prodMk hξ)
  exact (measurable_subtype_coe.snd.comp hm').stronglyMeasurable

end
end AZCondensed.Model
