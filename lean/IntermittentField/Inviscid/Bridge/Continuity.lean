module

public import IntermittentField.Inviscid.Bridge.Cutoff
public import AnomalousScaling.Frozen.Defs.solutionFun
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.LocalStability.Reg.Interior
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Field
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.FractionalNecas.OpenCube
public import SpontaneousStochasticity.Resolvent.Killed.CubeHolder
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! Continuity up to the boundary for the affine Dirichlet solution at positive viscosity. -/

public section

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling
open Homogenization Homogenization.Book.Ch02 MeasureTheory DivergenceFormProcess.Form
open Algsuperdiff.StochasticProcess.Common.Regularity
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section4.Provider.ExcessDecay
open SpontaneousStochasticity
open scoped ENNReal

namespace IntermittentField

private theorem ivbridge_cube_eq_openCube {d : ℕ} (m : ℤ) :
    cube (0 : Vec d) m = openCube 0 ((3 : ℝ) ^ m) := by
  rw [Classical.openCube_eq_supBall 0 (zpow_pos three_pos _)]
  ext x
  exact mem_cube_iff_norm_sub_lt

theorem ivbridge_axisCube_closure {d : ℕ} (z : Vec d) {L : ℝ} (hL : 0 < L) :
    closure (axisCube z L) = {x | MemAxisCubeClosure z L x} := by
  rw [axisCube, closure_pi_set]
  ext x
  simp only [Set.mem_pi, Set.mem_univ, true_implies, closure_Ioo (ne_of_lt (lt_add_of_pos_right _ hL)),
    Set.mem_Icc, Set.mem_ofPred_eq, MemAxisCubeClosure]

private theorem ivbridge_norm_eq {d : ℕ} (A : Mat d) :
    ‖matrixToHilbertOperator A‖ = matrixOperatorNorm A := by
  have he : matrixToHilbertOperator A = Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A := by
    ext x i
    rfl
  rw [he, matrixOperatorNorm]

theorem ivbridge_affine_load {d : ℕ} {U : Set (Vec d)}
    (hU : Bornology.IsBounded U) {a : CoeffField d} (ha : IsUniformlyElliptic U a)
    (ξ : Vec d) (w : H10Function U)
    (hw : IsWeakSolution U a ξ 0 (ZeroTraceSobolev.ofH10Function w)) :
    IsMatrixDivFormWeakSolutionZerothOrderOn a U w.toH1Function 0
      (fun x ↦ matVecMul (a x) ξ) := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
  intro φ
  have h := hw (ZeroTraceSobolev.ofH10Function φ)
  rw [ZeroTraceSobolev.gradient_ofH10Function, ZeroTraceSobolev.gradient_ofH10Function] at h
  have he (v : H10Function U) :
      hilbertVectorL2ToVectorL2 v.toH1Function.gradToHilbertVectorL2 =ᵐ[volume.restrict U]
        v.toH1Function.grad := by
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 v.toH1Function.gradToHilbertVectorL2,
      v.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hx'
    rw [hx, hx']
    exact HilbertVec.toVec_ofVec _
  have hzero : (∫ x in U, vecDot ((0 : VectorL2 U) x)
      (hilbertVectorL2ToVectorL2 φ.toH1Function.gradToHilbertVectorL2 x)) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict U)] with x hx
    rw [hx]
    exact vecDot_zero_left _
  rw [hzero, neg_zero] at h
  have hsum : (∫ x in U, (vecDot (matVecMul (a x) ξ) (φ.toH1Function.grad x) +
        vecDot (matVecMul (a x) (w.toH1Function.grad x)) (φ.toH1Function.grad x))) = 0 := by
    refine (integral_congr_ae ?_).trans h
    filter_upwards [he w, he φ] with x hx hφ
    rw [hx, hφ, matVecMul_add, vecDot_add_left]
  have hInt (F : Vec d → Vec d) (hF : MemLp F 2 (volume.restrict U)) :
      Integrable (fun x ↦ vecDot (matVecMul (a x) (F x)) (φ.toH1Function.grad x))
        (volume.restrict U) := by
    apply integrable_finsetSum
    intro i _
    have hflux : MemLp (fun x ↦ matVecMul (a x) (F x) i) 2 (volume.restrict U) := by
      exact memLp_finsetSum _ fun j _ ↦ (ha.1 i j).mul (hF.eval j)
    exact hflux.integrable_mul (φ.toH1Function.grad_memL2 i)
  rw [integral_add (hInt _ (memLp_const ξ)) (hInt _ (MemLp.of_eval w.toH1Function.grad_memL2))] at hsum
  simpa only [Pi.zero_apply, zero_mul, integral_zero, zero_sub] using eq_neg_of_add_eq_zero_right hsum

private theorem ivbridge_axis_rep {d : ℕ} [NeZero d] (hd : 2 ≤ d) {U : Set (Vec d)}
    {z : Vec d} {L : ℝ} (hL : 0 < L) (hU : U = axisCube z L)
    (hDom : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {ν : ℝ} (hν : 0 < ν)
    (k : CoeffField d) (hk : Continuous k) (hskew : ∀ x, matTranspose (k x) = -k x)
    {θ K : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (hK : 0 ≤ K)
    (hholder : ∀ x ∈ closure U, ∀ y ∈ closure U,
      matrixOperatorNorm (k x - k y) ≤ K * vecNorm (x - y) ^ θ)
    {a : CoeffField d} (hsplit : a = fun x ↦ ν • (1 : Mat d) + k x)
    (ha : IsUniformlyElliptic U a) (ξ : Vec d) :
    ∃ v : Vec d → ℝ, ContinuousOn v (closure U) ∧
      v =ᵐ[volume.restrict U] TwoLevel.solutionFun U hDom _ ha ξ 0 ∧
      ∀ x ∈ frontier U, v x = vecDot ξ x := by
  subst U
  subst a
  let Q := axisCube z L
  let a : CoeffField d := fun x ↦ ν • (1 : Mat d) + k x
  let w := solutionZeroTrace Q hDom a ha ξ 0
  obtain ⟨u, hu⟩ := Resolvent.killed_exists_h10_lift (isOpenBoundedConvexDomain_axisCube z L) w
  have hweak : IsWeakSolution Q a ξ 0 (ZeroTraceSobolev.ofH10Function u) := by
    rw [hu]
    exact (eq_solution_iff Q hDom a ha ξ 0 w).1 rfl
  have hGcont : Continuous fun x ↦ matVecMul (a x) ξ := by
    refine continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦ ?_
    exact (((continuous_const.add hk).matrix_elem i j)).mul continuous_const
  have hG : MemLp (fun x ↦ matVecMul (a x) ξ) ⊤ (volume.restrict Q) := by
    obtain ⟨B, hB⟩ := hDom.2.1.isCompact_closure.exists_bound_of_continuousOn hGcont.continuousOn
    exact MemLp.of_bound hGcont.aestronglyMeasurable B
      ((ae_restrict_mem hDom.1.measurableSet).mono fun x hx ↦ hB x (subset_closure hx))
  obtain ⟨_, _, hreg⟩ := Resolvent.killed_cube_holder hd hL hθ hν hK
  have hclose := ivbridge_axisCube_closure z hL
  have hkc : ContinuousOn k {x | MemAxisCubeClosure z L x} := hclose ▸ hk.continuousOn
  have hmod (x y : Vec d) (hx : MemAxisCubeClosure z L x) (hy : MemAxisCubeClosure z L y) :
      ‖matrixToHilbertOperator (k y - k x)‖ ≤ K * euclideanNorm (y - x) ^ θ := by
    rw [ivbridge_norm_eq, euclideanNorm_eq_norm_ofVec]
    have hx' : x ∈ closure Q := by rw [hclose]; exact hx
    have hy' : y ∈ closure Q := by rw [hclose]; exact hy
    exact hholder y hy' x hx'
  obtain ⟨v, hvc, hva, hvb, -⟩ := hreg z le_rfl hkc (fun x _ ↦ hskew x) hmod
    MemLp.zero hG u (ivbridge_affine_load hDom.2.1 ha ξ u hweak)
  have hvc' : ContinuousOn v (closure Q) := hclose.symm ▸ hvc
  have hℓ : Continuous fun x : Vec d ↦ vecDot ξ x := by
    exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
  refine ⟨fun x ↦ vecDot ξ x + v x, hℓ.continuousOn.add hvc', ?_, ?_⟩
  · have hval := u.toH1Function.coeFn_toScalarL2
    rw [← ZeroTraceSobolev.toL2_ofH10Function, hu] at hval
    filter_upwards [hva, hval] with x hx hx'
    exact congrArg (vecDot ξ x + ·) (hx.trans hx'.symm)
  · intro x hx
    have hc : x ∈ closure Q := hx.1
    have hn : x ∉ Q := fun h ↦ hx.2 (hDom.1.interior_eq.symm ▸ h)
    have hc' : x ∈ {y | MemAxisCubeClosure z L y} := hclose ▸ hc
    change vecDot ξ x + v x = vecDot ξ x
    rw [hvb x hc' hn, add_zero]

/-- At every positive viscosity and every slope the affine Dirichlet solution has a continuous
representative on the closed unit cube, with the prescribed trace, on the common regularity event. -/
theorem ivbridge_continuous_solution {d : ℕ} [NeZero d] (hd : 2 ≤ d) (M : ABKModel d)
    (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) {ω : ℤ → ShellField d}
    (hω : ω ∈ ivbridge_regEvent M) (ν : {v : ℝ // 0 < v}) (ξ : Vec d) :
    ∃ v : Vec d → ℝ, ContinuousOn v (closure (cube (0 : Vec d) 0)) ∧
      v =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
        TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
          (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0 ∧
      ∀ x ∈ frontier (cube (0 : Vec d) 0), v x = vecDot ξ x := by
  let k : CoeffField d := fun x ↦ coeffField 0 0 ω x
  let Q := cube (0 : Vec d) 0
  have hQ : Q = axisCube (FractionalNecas.necasCubeCorner (0 : Vec d) 1) 1 := by
    dsimp only [Q]
    rw [ivbridge_cube_eq_openCube, zpow_zero, FractionalNecas.necas_cube_eq_axisCube]
  have hsplit : (fun x ↦ coeffField ν.1 0 ω x) = fun x ↦ ν.1 • (1 : Mat d) + k x :=
    funext (ivbridge_coeffField_split ν.1 0 ω)
  have hk : ∀ x, matTranspose (k x) = -k x := by
    intro x
    ext i j
    have h := coeffField_add_swap 0 0 ω x i j
    simp only [mul_zero, zero_mul] at h
    exact eq_neg_of_add_eq_zero_right h
  obtain ⟨K, hK, hholder⟩ := ivbridge_cutoff_holder M hγ hω 0
  have hθ : M.gamma / 2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨half_pos hγ.1, by linarith only [hγ.2]⟩
  exact ivbridge_axis_rep hd one_pos hQ (cube_isDomain 0 0) ν.2 k
    (continuous_coeffField 0 0 ω) hk hθ hK hholder hsplit
    (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ

end IntermittentField
