module

public import SpontaneousStochasticity.Viscous.Stopped.StoppedEvaluation
public import SpontaneousStochasticity.Viscous.Kernel.Barrier
public import SpontaneousStochasticity.Frozen.Defs.IsViscousPathFamily
import SpontaneousStochasticity.Viscous.Exist.Euclidean
import SpontaneousStochasticity.Viscous.Kernel.Identification
import SpontaneousStochasticity.Viscous.Tests.Uniqueness
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.LiveRestrictionMarginals
import MarkovProcess.Feller.Resolvent
import MarkovProcess.Trajectory.DynkinStopping

/-! # Dynkin's formula for whole-space resolvent values on the live process -/

public section

namespace SpontaneousStochasticity.Viscous

open DivergenceFormProcess.Form DivergenceFormProcess.LiveRestriction
open Homogenization MarkovProcess MarkovProcess.Semigroup MarkovProcess.SubMarkovKernelSemigroup
open MeasureTheory Set
open scoped ENNReal NNReal BoundedContinuousFunction ZeroAtInfty

noncomputable section

variable {d : ℕ} [NeZero d] {gamma : ℝ} {hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32}
  {j : OmegaReg d gamma} {nu : {v : ℝ // 0 < v}} {L : Vec d → PathLaw d}

/-- A whole-space resolvent value obeys the bounded-time Dynkin identity on
any open cube, with its scalar elliptic residual as the source. -/
theorem viscous_stopped_resolvent_dynkin (hd : 2 ≤ d)
    (hL : IsViscousPathFamily hgamma j nu L) (z : Vec d) (r : ℝ)
    (μ : PositiveShift) (g : C₀(Vec d, ℝ)) (t : NNReal) (x : Vec d) :
    let Q := openCube z r
    let R := (viscousC0BarrierData hgamma j nu hd).resolvent
    let Z := R.toContractiveResolvent.operator μ g
    let F := g - (μ : ℝ) • Z
    let f : Q →ᵇ ℝ := F.toBCF.compContinuous ⟨Subtype.val, continuous_subtype_val⟩
    (∫ w, Z (w (ContinuousPath.exitTimeTrunc Q t w)) ∂(L x).toMeasure) =
      Z x - ∫ w, cubeStoppedIntegral Q t f w ∂(L x).toMeasure := by
  dsimp only
  let Q := openCube z r
  let R := (viscousC0BarrierData hgamma j nu hd).resolvent
  let Z := R.toContractiveResolvent.operator μ g
  let F := g - (μ : ℝ) • Z
  let f : Q →ᵇ ℝ := F.toBCF.compContinuous ⟨Subtype.val, continuous_subtype_val⟩
  let hreg := viscousOnePointRegular hgamma j nu hd
  let := hreg.metricSpace
  let := hreg.completeSpace
  let U := ((↑) : Vec d → OnePoint (Vec d)) '' Q
  have hU : IsOpen U := OnePoint.isOpen_image_coe.mpr (viscousCube_domain z r).isOpen
  let P := R.onePointKernelSemigroup
  let hP := R.isConservative_onePointKernelSemigroup
  let hFeller := R.isFellerKernelSemigroup_onePointKernelSemigroup
  let S := hFeller.c0Semigroup
  let G := PositiveC0ContractiveResolvent.onePointAssemble g 0
  let Zc := S.resolvent μ G
  let Zdom : S.generatorDomain := ⟨Zc, S.resolvent_mem_generatorDomain μ G⟩
  have hZc : Zc = PositiveC0ContractiveResolvent.onePointAssemble Z 0 := by
    change R.onePointResolvent.isFellerKernelSemigroup_kernelSemigroup.c0Semigroup.resolvent μ G = _
    rw [R.onePointResolvent.resolvent_c0Semigroup_kernelSemigroup,
      R.onePointResolvent_operator, PositiveC0ContractiveResolvent.onePointRemainder_assemble,
      PositiveC0ContractiveResolvent.onePointAssemble_infty, mul_zero]
  have hZ (y : Vec d) : Zc (y : OnePoint (Vec d)) = Z y := by
    rw [hZc, PositiveC0ContractiveResolvent.onePointAssemble_coe, add_zero]
  have hGen (y : Vec d) : S.generator Zdom (y : OnePoint (Vec d)) = -F y := by
    change S.generator ⟨S.resolvent μ G, S.resolvent_mem_generatorDomain μ G⟩ _ = _
    rw [S.generator_resolvent, ZeroAtInftyContinuousMap.sub_apply,
      ZeroAtInftyContinuousMap.smul_apply, hZ,
      PositiveC0ContractiveResolvent.onePointAssemble_coe, add_zero]
    simp only [F, ZeroAtInftyContinuousMap.sub_apply, ZeroAtInftyContinuousMap.smul_apply,
      smul_eq_mul, neg_sub]
  let e := pathPostcomp (liveEmbedding (Vec d))
  have he : MeasurableEmbedding e := livePath_measurableEmbedding
  have hmap : ((L x).toMeasure.map e) = IsConservative.continuousProcess P hP
      (x : OnePoint (Vec d)) := by
    rw [isViscousPathFamily_unique hd hL (livePathLaw_isViscousPathFamily hgamma j nu hd)]
    exact livePathLaw_map_livePath hreg (viscous_kernel_identification hgamma j nu hd).1 x
  have hT (w : ContinuousPath (Vec d)) :
      ContinuousPath.exitTimeTrunc U t (e w) = ContinuousPath.exitTimeTrunc Q t w := by
    have hexit : ContinuousPath.exitTime U (e w) = ContinuousPath.exitTime Q w :=
      exitTime_image_pathPostcomp (liveEmbedding (Vec d)) injective_liveCoe Q w
    apply ENNReal.coe_inj.mp
    exact (ContinuousPath.coe_exitTimeTrunc_ennreal U t (e w)).trans
      ((congrArg (fun a : ℝ≥0∞ => min a (t : ℝ≥0∞)) hexit).trans
        (ContinuousPath.coe_exitTimeTrunc_ennreal Q t w).symm)
  let evalObs (w : ContinuousPath (OnePoint (Vec d))) :=
    Zc (w (ContinuousPath.exitTimeTrunc U t w))
  let genObs (w : ContinuousPath (OnePoint (Vec d))) :=
    ∫ s in (0 : ℝ)..(ContinuousPath.exitTimeTrunc U t w : ℝ),
      S.generator Zdom (w (Real.toNNReal s))
  have hdyn := hFeller.integral_eval_stoppingTime_sub_eq_integral_integral_generator hP
    hreg.kolmogorovRegular Zdom (ContinuousPath.exitTimeTrunc U t)
    (ContinuousPath.isStoppingTime_exitTimeTrunc U hU t)
    (ContinuousPath.exitTimeTrunc_le U t) (x : OnePoint (Vec d))
  have hmEval := he.integral_map (μ := (L x).toMeasure) evalObs
  have hmGen := he.integral_map (μ := (L x).toMeasure) genObs
  have hlive :
      (∫ w, evalObs (e w) ∂(L x).toMeasure) - Zc (x : OnePoint (Vec d)) =
        ∫ w, genObs (e w) ∂(L x).toMeasure := by
    calc
      _ = (∫ w, evalObs w ∂((L x).toMeasure.map e)) - Zc (x : OnePoint (Vec d)) :=
        congrArg (· - Zc (x : OnePoint (Vec d))) hmEval.symm
      _ = ∫ w, genObs w ∂((L x).toMeasure.map e) :=
        (congrArg (fun m => (∫ w, evalObs w ∂m) - Zc (x : OnePoint (Vec d))) hmap).trans
          (hdyn.trans (congrArg (fun m => ∫ w, genObs w ∂m) hmap.symm))
      _ = _ := hmGen
  have hEval (w : ContinuousPath (Vec d)) :
      evalObs (e w) = Z (w (ContinuousPath.exitTimeTrunc Q t w)) := by
    exact (congrArg (fun a : NNReal => Zc (e w a)) (hT w)).trans (hZ _)
  have hLoad (w : ContinuousPath (Vec d)) : genObs (e w) = -cubeStoppedIntegral Q t f w := by
    calc
      _ = ∫ s in (0 : ℝ)..(ContinuousPath.exitTimeTrunc Q t w : ℝ),
          S.generator Zdom (e w (Real.toNNReal s)) :=
        congrArg (fun a : NNReal => ∫ s in (0 : ℝ)..(a : ℝ),
          S.generator Zdom (e w (Real.toNNReal s))) (hT w)
      _ = _ := by
        have hgen : (fun s : ℝ => S.generator Zdom (e w (Real.toNNReal s))) =
            fun s => -F (w (Real.toNNReal s)) :=
          funext (fun _ => hGen _)
        rw [hgen, intervalIntegral.integral_neg,
          cubeStoppedIntegral_eq_interval_of_eqOn t f (G := fun y => F y) (fun _ _ => rfl) w]
  simp only [hEval, hLoad, hZ, integral_neg] at hlive
  linarith only [hlive]

end

end SpontaneousStochasticity.Viscous
