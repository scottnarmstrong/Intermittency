module

public import AZCondensed.Maximal.FunctionB.AffineSolution
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
public import Mathlib.MeasureTheory.Measure.NullMeasurable
import AZCondensed.Model.Measurability.Dirichlet
import AZCondensed.Model.Series.ShellSeries
import AZCondensed.Model.Solution.SlopeLinearity
import AZCondensed.Prelim.Cubes.Geometry
import Homogenization.Ambient.CoefficientFieldHilbert
import Homogenization.Sobolev.Foundations.CoerciveH1
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.NormalizedEnergy
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # Measurability of the affine solution sizes used in the local moments. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported

namespace AZCondensed.Maximal

variable {d : ℕ}

private theorem affine_coeffField_measurable (ν : ℝ) (m : ℤ) :
    Measurable (coeffField (d := d) ν m) := by
  apply measurable_of_restrict_of_restrict_compl (Cutoff.measurableSet_lowerTailGoodSet d)
  · change Measurable (fun ω : Cutoff.CutoffSample d ↦ coeffField ν m ω.val)
    have h : (fun ω : Cutoff.CutoffSample d ↦ coeffField ν m ω.val) =
        Cutoff.coefficientCutoff ν m := funext fun ω ↦ dite_eq_left ω.property
    rw [h]
    exact Cutoff.measurable_coefficientCutoff ν m
  · have h : (Cutoff.lowerTailGoodSet d)ᶜ.domRestrict (coeffField ν m) =
        fun _ ↦ RegCoeffField.constRegCoeffField (ν • (1 : Mat d)) :=
      funext fun ω ↦ dite_eq_right ω.property
    rw [h]
    exact measurable_const

private theorem local_restrictLp_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W Q : Set (Vec d)} (hQ : Q ⊆ W) (f : Lp E 2 (volume.restrict W)) :
    let hμ : (volume.restrict W).restrict Q = volume.restrict Q :=
      Measure.restrict_restrict_of_subset hQ
    let hpres : MeasurePreserving id (volume.restrict Q) ((volume.restrict W).restrict Q) :=
      ⟨measurable_id, Measure.map_id.trans hμ.symm⟩
    Lp.compMeasurePreservingₗᵢ ℝ id hpres
      (LpToLpRestrictCLM (Vec d) E ℝ (volume.restrict W) 2 Q f)
      =ᵐ[volume.restrict Q] f := by
  intro hμ hpres
  have H := Lp.coeFn_compMeasurePreserving
    (LpToLpRestrictCLM (Vec d) E ℝ (volume.restrict W) 2 Q f) hpres
  refine H.trans ?_
  exact hμ ▸ LpToLpRestrictCLM_coeFn ℝ Q f

/-- An affine solution, its zero-trace defect and its gradient are measurably
represented in their local Sobolev carriers. -/
theorem affine_cube_quantities_aemeasurable (M : ABKModel d) (z : Vec d) (m : ℤ)
    (Q : Set (Vec d)) (hQo : IsOpen Q) (hQ : Q ⊆ cube z m) (j : ℤ)
    (η : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → Vec d)
    (hη : AEMeasurable η M.P.toMeasure.completion) :
    let Ω := NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure
    let μ := M.P.toMeasure.completion
    let u := fun ω : Ω ↦ harmonicCubeSobolev M z m ω (η ω)
    AEMeasurable (fun ω : Ω ↦ oscillationScaled m (cube z m) (u ω).toFun) μ ∧
    AEMeasurable (fun ω : Ω ↦ vectorNormalizedL2On Q (u ω).grad) μ ∧
    AEStronglyMeasurable (fun ω : Ω ↦ ((u ω).restrict hQo hQ).gradToHilbertVectorL2) μ ∧
    AEMeasurable (fun ω : Ω ↦ oscillationScaled j Q (fun y ↦ u ω y - vecDot (η ω) y)) μ := by
  intro Ω μ u
  let : NeZero d := neZero_of_model M
  let W := cube z m
  have hW : IsOpenBoundedConvexDomain W := by
    refine ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1.isBoundedDomain, ?_⟩
    change Convex ℝ (cube z m)
    rw [Prelim.cube_eq_axisCube]
    exact convex_axisCube _ _
  let : IsFiniteMeasure (volumeMeasureOn W) := hW.isFiniteMeasure_restrict_volume
  let : IsFiniteMeasure (volume.restrict W) := hW.isFiniteMeasure_restrict_volume
  let a := coeffField (d := d) M.nu m
  let ha (ω : Ω) := coeffField_isUniformlyElliptic M.nu_pos m ω hW.isBoundedDomain.isBounded
  let w (ω : Ω) := solutionZeroTrace W ⟨hW.1, hW.isBoundedDomain.isBounded⟩ (a ω) (ha ω) (η ω) 0
  have hc := (Model.shell_series_ae M).2
  have hm (x : Vec d) : Measurable (fun ω : Ω ↦ a ω x) :=
    (measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦
      (measurable_apply_entry x i j).comp (affine_coeffField_measurable M.nu m)).nullMeasurable.measurable'
  have hw : StronglyMeasurable w := Model.stronglyMeasurable_solutionZeroTrace_continuous
    M.nu_pos ⟨hW.1, hW.isBoundedDomain.isBounded⟩ (fun ω : Ω ↦ a ω)
    (fun ω ↦ (hc ω m).1) (fun ω ↦ (hc ω m).2) (fun x _ ↦ hm x) ha η
    (hη.nullMeasurable.measurable_of_complete)
  let R (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
      Lp E 2 (volume.restrict W) →L[ℝ] Lp E 2 (volume.restrict Q) :=
    let hμ : (volume.restrict W).restrict Q = volume.restrict Q :=
      Measure.restrict_restrict_of_subset hQ
    let hpres : MeasurePreserving id (volume.restrict Q) ((volume.restrict W).restrict Q) :=
      ⟨measurable_id, Measure.map_id.trans hμ.symm⟩
    (Lp.compMeasurePreservingₗᵢ ℝ id hpres).toContinuousLinearMap.comp
      (LpToLpRestrictCLM (Vec d) E ℝ (volume.restrict W) 2 Q)
  have hR (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Lp E 2 (volume.restrict W)) :
      R E f =ᵐ[volume.restrict Q] f := local_restrictLp_ae hQ f
  let : IsFiniteMeasure (volumeMeasureOn Q) := isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top hW.isBoundedDomain.volume_lt_top.ne (measure_mono hQ))
  let s (ω : Ω) := ZeroTraceSobolev.toL2 (w ω)
  have hs : AEStronglyMeasurable s μ :=
    ZeroTraceSobolev.toL2.continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable
  have hηs : AEStronglyMeasurable η μ := hη.aestronglyMeasurable
  have hosc {U : Set (Vec d)} [IsFiniteMeasure (volumeMeasureOn U)]
      (f : H1Function U) (l : ℤ) :
      oscillationScaled l U f.toFun =
        (3 : ℝ) ^ (-l) * ‖subAverageValueCLM f.toScalarL2‖ / Real.sqrt (volume U).toReal := by
    have hcoe : f.subAverage.toScalarL2 =ᵐ[volume.restrict U]
        fun y ↦ f.toFun y - volumeAverage U f.toFun :=
      f.subAverage.coeFn_toScalarL2.trans (Filter.Eventually.of_forall fun y ↦ H1Function.subAverage_apply f y)
    have hmem : MemL2On U (fun y ↦ f.toFun y - volumeAverage U f.toFun) :=
      (Lp.memLp f.subAverage.toScalarL2).ae_eq hcoe
    rw [oscillationScaled, ← H1Function.toScalarL2_subAverage_eq_subAverageValueCLM,
      Lp.norm_def, normalizedL2On_eq_toReal_eLpNorm_div hmem, eLpNorm_congr_ae hcoe, mul_div_assoc]
  constructor
  · let ℓ : Vec d →ₗ[ℝ] ScalarL2 W :=
      { toFun := fun ξ ↦ ((vecDot_memLp_cube ξ z m).toLp (fun x ↦ vecDot ξ x))
        map_add' := by
          intro ξ ζ
          apply Lp.ext
          filter_upwards [(vecDot_memLp_cube (ξ + ζ) z m).coeFn_toLp,
            (vecDot_memLp_cube ξ z m).coeFn_toLp,
            (vecDot_memLp_cube ζ z m).coeFn_toLp, Lp.coeFn_add
              ((vecDot_memLp_cube ξ z m).toLp _) ((vecDot_memLp_cube ζ z m).toLp _)]
              with y hsum hξ hζ hr
          rw [hsum, hr, Pi.add_apply, hξ, hζ, vecDot_add_left]
        map_smul' := by
          intro c ξ
          apply Lp.ext
          filter_upwards [(vecDot_memLp_cube (c • ξ) z m).coeFn_toLp,
            (vecDot_memLp_cube ξ z m).coeFn_toLp,
            Lp.coeFn_smul c ((vecDot_memLp_cube ξ z m).toLp _)] with y hsm hξ hr
          simp only [RingHom.id_apply]
          rw [hsm, hr, Pi.smul_apply, hξ, vecDot_smul_left]
          rfl }
    let U : Ω → ScalarL2 W := fun ω ↦ ℓ (η ω) + s ω
    have hU : AEStronglyMeasurable U μ :=
      (ℓ.continuous_of_finiteDimensional.comp_aestronglyMeasurable hηs).add hs
    have hval (ω : Ω) : (u ω).toScalarL2 = U ω := by
      apply Lp.ext
      filter_upwards [(u ω).coeFn_toScalarL2, (vecDot_memLp_cube (η ω) z m).coeFn_toLp,
        Lp.coeFn_add (ℓ (η ω)) (s ω)] with y hu hy hsum
      rw [hu, hsum, Pi.add_apply]
      change harmonicCubeFun M z m ω (η ω) y =
        ((vecDot_memLp_cube (η ω) z m).toLp _) y + s ω y
      rw [hy]
      rfl
    simp_rw [hosc, hval]
    exact (((subAverageValueCLM.continuous.comp_aestronglyMeasurable hU).norm.aemeasurable).const_mul _).div_const _
  · let grad (ω : Ω) : HilbertVectorL2 W :=
      Lp.constL 2 (volume.restrict W) ℝ (HilbertVec.ofVec (η ω)) + ZeroTraceSobolev.gradient (w ω)
    have hgrad : AEStronglyMeasurable grad μ :=
      (((Lp.constL 2 (volume.restrict W) ℝ).continuous.comp
        (HilbertVec.ofVecL d).continuous).comp_aestronglyMeasurable hηs).add
        (ZeroTraceSobolev.gradient.continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable)
    let v := fun ω : Ω ↦ (u ω).restrict hQo hQ
    have hvg (ω : Ω) : (v ω).gradToHilbertVectorL2 = R (HilbertVec d) (grad ω) := by
      apply Lp.ext
      refine (v ω).coeFn_gradToHilbertVectorL2.trans ((hR _ _).trans ?_).symm
      refine ae_restrict_of_ae_restrict_of_subset hQ ?_
      filter_upwards [Lp.coeFn_add
        (Lp.constL 2 (volume.restrict W) ℝ (HilbertVec.ofVec (η ω))) (ZeroTraceSobolev.gradient (w ω)),
        Lp.coeFn_const (p := 2) (μ := volume.restrict W) (c := HilbertVec.ofVec (η ω)),
        coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (w ω))] with y hy hc hg
      rw [hy, Pi.add_apply]
      change (Lp.const 2 (volume.restrict W) (HilbertVec.ofVec (η ω))) y + _ = _
      rw [hc]
      change _ = HilbertVec.ofVec (harmonicCubeGrad M z m ω (η ω) y)
      have hHg : harmonicCubeGrad M z m ω (η ω) y =
          η ω + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (w ω)) y := rfl
      rw [hHg, hg]
      rfl
    have hV : AEStronglyMeasurable (fun ω : Ω ↦ (v ω).gradToHilbertVectorL2) μ := by
      simp_rw [hvg]
      exact (R (HilbertVec d)).continuous.comp_aestronglyMeasurable hgrad
    refine ⟨?_, hV, ?_⟩
    · have hEq (ω : Ω) : vectorNormalizedL2On Q (u ω).grad =
          ‖(v ω).gradToHilbertVectorL2‖ / Real.sqrt (volume Q).toReal := by
        change vectorNormalizedL2On Q (v ω).grad = _
        rw [vectorNormalizedL2On_eq_toReal_eLpNorm_div (v ω).grad_memVectorL2, Lp.norm_def,
          eLpNorm_congr_ae (v ω).coeFn_gradToHilbertVectorL2]
        rfl
      simp_rw [hEq]
      exact hV.norm.aemeasurable.div_const _
    · let f (ω : Ω) := v ω - (H1Function.affineOnIsSobolevRegularDomain
        hW.isSobolevRegularDomain (η ω)).restrict hQo hQ
      have hfun (ω : Ω) : (f ω).toFun = fun y ↦ u ω y - vecDot (η ω) y := by
        funext y
        simp only [f, H1Function.sub_toFun]
        change u ω y - H1Function.affineOnIsSobolevRegularDomain hW.isSobolevRegularDomain (η ω) y =
          u ω y - vecDot (η ω) y
        rw [H1Function.affineOnIsSobolevRegularDomain_apply]
        rfl
      have hf (ω : Ω) : (f ω).toScalarL2 = R ℝ (s ω) := by
        apply Lp.ext
        refine (f ω).coeFn_toScalarL2.trans ((hR _ _).trans ?_).symm
        refine ae_restrict_of_ae_restrict_of_subset hQ ?_
        exact Filter.Eventually.of_forall fun y ↦ by
          rw [hfun]
          change s ω y = vecDot (η ω) y + s ω y - vecDot (η ω) y
          ring
      simp_rw [← hfun, hosc, hf]
      exact (((subAverageValueCLM.continuous.comp_aestronglyMeasurable
        ((R ℝ).continuous.comp_aestronglyMeasurable hs)).norm.aemeasurable).const_mul _).div_const _

end AZCondensed.Maximal
