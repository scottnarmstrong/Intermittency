module

public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.InteriorContinuity
import Algsuperdiff.Section4.Support.Dirichlet
import Homogenization.Geometry.ConvexDomain

/-! Interior continuity of the Dirichlet response.
Adapted from `AnomalousScaling/Ext/Increment/Continuity.lean` and
`AnomalousScaling/Weighted/Basic/Homogeneity.lean`. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open scoped ENNReal Pointwise

namespace AZCondensed

variable {d : ℕ}

private theorem exists_h1 [NeZero d] {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) {a : CoeffField d} {ξ : Vec d} {g : VectorL2 U}
    {w : ZeroTraceSobolev U} (hw : IsWeakSolution U a ξ g w) :
    ∃ u : H1Function U,
      u.toFun =ᵐ[volume.restrict U] (fun x ↦ vecDot ξ x + ZeroTraceSobolev.toL2 w x) ∧
      IsDivFormWeakSolutionOn a U u g := by
  have : IsFiniteMeasure (volumeMeasureOn U) :=
    hU.isBoundedDomain.isFiniteMeasure_restrict_volume
  obtain ⟨ψ, hψ1, hψ2⟩ := ZeroTraceSobolev.exists_h10Function hU w
  set u : H1Function U :=
    H1Function.affineOnIsSobolevRegularDomain hU.isSobolevRegularDomain ξ + ψ.toH1Function
  have hgrad : u.grad =ᵐ[volume.restrict U]
      (fun x ↦ ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x) := by
    rw [← hψ2]
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 ψ.toH1Function.gradToHilbertVectorL2,
      ψ.toH1Function.coeFn_gradToHilbertVectorL2] with x h1 h2
    rw [h1, h2]
    change (H1Function.affineOnIsSobolevRegularDomain hU.isSobolevRegularDomain ξ).grad x +
      ψ.toH1Function.grad x = _
    rw [H1Function.affineOnIsSobolevRegularDomain_grad]
    rfl
  have hfun : u.toFun = fun x ↦ vecDot ξ x + ψ.toH1Function.toFun x := funext fun x ↦
    congrArg (· + ψ.toH1Function.toFun x)
      (H1Function.affineOnIsSobolevRegularDomain_apply hU.isSobolevRegularDomain ξ x)
  refine ⟨u, ?_, fun φ ↦ ?_⟩
  · rw [← hψ1, hfun]
    filter_upwards [ψ.toH1Function.coeFn_toScalarL2] with x hx
    rw [hx]
  have h := hw (ZeroTraceSobolev.ofH10Function φ)
  rw [ZeroTraceSobolev.gradient_ofH10Function] at h
  have hφ : hilbertVectorL2ToVectorL2 φ.toH1Function.gradToHilbertVectorL2
      =ᵐ[volume.restrict U] φ.toH1Function.grad := by
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 φ.toH1Function.gradToHilbertVectorL2,
      φ.toH1Function.coeFn_gradToHilbertVectorL2] with x h1 h2
    rw [h1, h2]
    rfl
  refine Eq.trans (integral_congr_ae ?_) (h.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [hgrad, hφ] with x h1 h2
    rw [h1, h2]
  · filter_upwards [hφ] with x hx
    rw [hx]

private theorem cont_a (ν : ℝ) (m : ℤ) (ω : ℤ → ShellField d) : Continuous (fun x ↦ coeffField ν m ω x) := by
  classical
  refine continuous_matrix fun i j ↦ ?_
  unfold coeffField
  split_ifs with h
  · simp only [Cutoff.coefficientCutoff_apply, Matrix.add_apply]
    exact continuous_const.add (Cutoff.continuous_cutoff_entry m ⟨ω, h⟩ i j)
  · exact continuous_const

private theorem symm_a (ν : ℝ) (m : ℤ) (ω : ℤ → ShellField d) (y : Vec d) :
    symmPart (coeffField ν m ω y) = ν • (1 : Mat d) := by
  classical
  ext i j
  unfold coeffField
  split_ifs with h
  · have hk : Cutoff.cutoff m ⟨ω, h⟩ y j i = -Cutoff.cutoff m ⟨ω, h⟩ y i j :=
      congrFun (congrFun (Cutoff.cutoff_skew m ⟨ω, h⟩ y) i) j
    have h1 : (1 : Mat d) j i = (1 : Mat d) i j := by simp [Matrix.one_apply, eq_comm]
    simp only [symmPart, Cutoff.coefficientCutoff_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, hk, h1]
    ring
  · have h1 : (1 : Mat d) j i = (1 : Mat d) i j := by simp [Matrix.one_apply, eq_comm]
    simp only [symmPart, RegCoeffField.constRegCoeffField_apply, Matrix.smul_apply, smul_eq_mul, h1]
    ring

private theorem dom (z : Vec d) (m : ℤ) : IsOpenBoundedConvexDomain (cube z m) := by
  refine ⟨(isOpen_openCubeSet _).vadd z, ?_, (convex_openCubeSet _).vadd z⟩
  obtain ⟨R, hR⟩ := ((isBounded_openCubeSet (originCube d m)).vadd z).exists_norm_le
  exact ⟨max R 1, by positivity, fun x hx i =>
    ((norm_le_pi_norm x i).trans (hR x hx)).trans (le_max_left _ _)⟩

/-- For EVERY ω, the point values in `observationVector` are those of the interior continuous
representative: `shrinkingAverageLimit F` is continuous on the cube and `= F` a.e. -/
theorem harmonicCubeFun_continuousRepresentative (M : ABKModel d) (z : Vec d) (m : ℤ) (ω : ℤ → ShellField d)
    (ξ : Vec d) :
    ContinuousOn (shrinkingAverageLimit (harmonicCubeFun M z m ω ξ)) (cube z m) ∧
      shrinkingAverageLimit (harmonicCubeFun M z m ω ξ) =ᵐ[volume.restrict (cube z m)]
        harmonicCubeFun M z m ω ξ := by
  have := neZero_of_model M
  have hU : IsOpen (cube z m) ∧ Bornology.IsBounded (cube z m) :=
    ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω hU.2
  obtain ⟨u, hu, hweak⟩ := exists_h1 (dom z m)
    (Classical.choose_spec (existsUnique_isWeakSolution hU ha ξ 0)).1
  have hs : IsScalarForcedWeakSolution (coeffField M.nu m ω) (cube z m) (fun _ ↦ 0) u := by
    refine ⟨MemLp.zero, fun φ ↦ ?_⟩
    rw [show (∫ x in cube z m, (0 : ℝ) * φ.toH1Function.toFun x) = 0 by simp]
    refine (hweak φ).trans ?_
    have hzero : (fun x ↦ vecDot ((0 : VectorL2 (cube z m)) x) (φ.toH1Function.grad x))
        =ᵐ[volume.restrict (cube z m)] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict (cube z m))] with x hx
      rw [hx]; exact zero_dotProduct _
    rw [integral_congr_ae hzero, integral_zero, neg_zero]
  obtain ⟨v, hv, hva, -⟩ := continuousOn_of_weakSolution_continuousCoeff M.shellPrefix.dimension hU.1 M.nu_pos
    (symm_a M.nu m ω) (((cont_a M.nu m ω).sub continuous_const).continuousOn)
    (show MemScalarLInfOn (cube z m) (fun _ ↦ 0) from MemLp.zero) hs
  have hvF : v =ᵐ[volume.restrict (cube z m)] harmonicCubeFun M z m ω ξ := hva.trans hu
  have e : Set.EqOn (shrinkingAverageLimit (harmonicCubeFun M z m ω ξ)) v (cube z m) := by
    intro x hx
    obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp hU.1 x hx
    have h : euclideanBall x s ⊆ cube z m := fun y hy => hsub (euclideanBall_subset_metricBall hs hy)
    exact shrinkingAverageLimit_eq_of_local hs (hv.mono h) (ae_restrict_of_ae_restrict_of_subset h hvF)
  refine ⟨hv.congr e, ?_⟩
  filter_upwards [hvF, ae_restrict_mem hU.1.measurableSet] with x hx hxW
  rw [e hxW, hx]

end AZCondensed
