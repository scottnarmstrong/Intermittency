module

public import AnomalousScaling.Frozen.Defs.solutionGrad
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.stoppedTime
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Prelim.Pullback.Solution
import IntermittentField.Inviscid.Cell.Cover
import LagrangianIntermittency.Frozen.coeffField_eq_anchoredStream_truncateShells
import LagrangianIntermittency.Frozen.cutoffDiffusion_spec
import LagrangianIntermittency.Paths.Measurable.Path
import LagrangianIntermittency.Paths.Measurable.Solution
import LagrangianIntermittency.Process.Dirichlet.Axis
import LagrangianIntermittency.Process.Dirichlet.Martingale
import LagrangianIntermittency.Process.Martingale.Basic
import LagrangianIntermittency.Process.Negate.Sample
import LagrangianIntermittency.Sobolev.Square.Equation
import SpontaneousStochasticity.Resolvent.Weak
import SpontaneousStochasticity.Viscous.Stopped.OccupationSplit
import SpontaneousStochasticity.Viscous.Stopped.ZeroBoundary

/-!
# Continuous sources (Step 2 of Proposition 4.4(d), 07:53)

Let `u = u_m[ξ]`, `T = T(□_m)` and `ω ∈ Ω_♮`. For a bounded continuous `f₀` let `w` solve
`-∇·a_m∇w = -f₀` in `ℓ_ξ² + H¹₀(□_m)` and put `E = w - u²`. Then `E` is continuous, vanishes off
`□_m`, `u² + E` satisfies the Dynkin identity with source `-f₀`, and
`∫_{□_m} |E| ≤ C ∫_{□_m} |2ν|∇u|² - f₀|` with `C` independent of `f₀`. The constant is the supremum
of the mean exit time of the diffusion of `-ω`, which bounds the solutions of the adjoint equation.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess SpontaneousStochasticity
  AnomalousScaling DivergenceFormProcess.Form Set Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace LagrangianIntermittency.Process

variable {d : ℕ}

/-- Zero-datum solutions of `-∇·a_m∇h = f` on `□_m` with bounded continuous `f`: they satisfy
`|h| ≤ C ‖f‖` with `C` the supremum of the mean exit time of the adjoint diffusion's sample. -/
private theorem ljmartA_load (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d)
    (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec d →ᵇ ℝ, ∃ h : H10Function (cube (0 : Vec d) m),
      IsScalarForcedWeakSolution (coeffField M.nu m ω).toFun (cube 0 m) f h.toH1Function ∧
        ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) m), |h.toH1Function.toFun x| ≤ ‖f‖ * C := by
  have : NeZero d := ⟨by omega⟩
  rw [IntermittentField.ivcell_cube_eq_openCube (0 : Vec d) m]
  have hr : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  set Q : Set (Vec d) := openCube 0 ((3 : ℝ) ^ m) with hQdef
  have hQd : IsOpenBoundedConvexDomain Q := Viscous.viscousCube_domain 0 _
  let j : OmegaReg d γ := ⟨truncateShells m ω, truncateShells_mem_omegaReg m hω⟩
  let ν : {v : ℝ // 0 < v} := ⟨M.nu, M.nu_pos⟩
  let L := cutoffDiffusion hd hγ ν m ω
  have hL : IsViscousPathFamily hγ j ν L := ((cutoffDiffusion_spec hd hγ ν m ω).1 hω).1
  obtain ⟨K, hK, hcoeff⟩ :=
    coeffField_eq_anchoredStream_truncateShells hγ M.nu m (ω := ω) hω
  have hcf : (coeffField M.nu m ω).toFun =
      fun x => (Viscous.viscousAnalyticData hγ j ν hd).a x + K := funext hcoeff
  let one : Q →ᵇ ℝ := BoundedContinuousFunction.const Q 1
  let T := Viscous.viscousCubeRep hγ j ν hd 0 hr 0 le_rfl (Viscous.extendCubeDatum Q one)
    (Viscous.measurable_extendCubeDatum 0 _ one) (Viscous.abs_extendCubeDatum_le_norm 0 _ one)
  obtain ⟨C, hC⟩ := hQd.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
    T.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun f ↦ ?_⟩
  let f' : Q →ᵇ ℝ := f.compContinuous ⟨Subtype.val, continuous_subtype_val⟩
  have hf' : ‖f'‖ ≤ ‖f‖ :=
    (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun x ↦ f.norm_coe_le_norm x.1
  obtain ⟨-, h, hhv, hweak⟩ := Viscous.viscousCubeRep_spec hγ j ν hd 0 hr 0 le_rfl
    (Viscous.extendCubeDatum Q f') (Viscous.measurable_extendCubeDatum 0 _ f')
    (Viscous.abs_extendCubeDatum_le_norm 0 _ f')
  simp only [zero_mul, sub_zero] at hweak
  have hext : ∀ᵐ x ∂volume.restrict Q, Viscous.extendCubeDatum Q f' x = f x :=
    (ae_restrict_mem hQd.isOpen.measurableSet).mono fun x hx ↦ by
      rw [Viscous.extendCubeDatum_apply, dite_eq_left hx]
      rfl
  refine ⟨h, ?_, ?_⟩
  · rw [hcf]
    refine (Resolvent.killedWeak_add_skew_const hK).2
      ⟨(memLp_congr_ae hext).1 hweak.1, fun v ↦ (hweak.2 v).trans (integral_congr_ae ?_)⟩
    filter_upwards [hext] with x hx
    rw [hx]
  · filter_upwards [hhv, ae_restrict_mem hQd.isOpen.measurableSet] with x hx hxQ
    have hint : Integrable (fun w : ContinuousPath (Vec d) ↦
        (ContinuousPath.exitTime Q w).toReal) (L x).toMeasure :=
      integrable_toReal_of_lintegral_ne_top
        (ContinuousPath.measurable_exitTime Q hQd.isOpen).aemeasurable
        (Viscous.viscous_mean_exit_finite hL 0 hr hxQ).ne
    have hT : T x = ∫ w, (ContinuousPath.exitTime Q w).toReal ∂(L x).toMeasure :=
      Viscous.viscous_mean_exit_eq_cubeRep hd hL 0 hr hxQ
    rw [hx, Viscous.viscousCubeRep_eq_integral_of_isViscousPathFamily hd hL 0 hr 0 le_rfl f' hxQ,
      ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hint.const_mul ‖f‖) ?_).trans ?_
    · filter_upwards [ae_lt_top (μ := (L x).toMeasure)
        (ContinuousPath.measurable_exitTime Q hQd.isOpen)
        (Viscous.viscous_mean_exit_finite hL 0 hr hxQ).ne] with w hw
      have hS : {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < ContinuousPath.exitTime Q w} =
          Ico 0 (ContinuousPath.exitTime Q w).toReal := by
        ext s
        exact and_congr_right fun hs ↦ ENNReal.ofReal_lt_iff_lt_toReal hs hw.ne
      change ‖Viscous.occupationIntegral Q 0 (Viscous.extendCubeDatum Q f') w‖ ≤ _
      rw [Viscous.occupationIntegral, hS]
      refine (norm_setIntegral_le_of_norm_le_const (C := ‖f‖) measure_Ico_lt_top
        fun s _ ↦ ?_).trans_eq ?_
      · rw [neg_zero, zero_mul, Real.exp_zero, one_mul]
        exact (Viscous.abs_extendCubeDatum_le_norm 0 _ f' _).trans hf'
      · rw [Real.volume_real_Ico_of_le ENNReal.toReal_nonneg, sub_zero]
    · rw [integral_const_mul, ← hT]
      exact mul_le_mul_of_nonneg_left
        (((le_abs_self _).trans (hC x (subset_closure hxQ))).trans (le_max_left _ _))
        (norm_nonneg _)

/-- A flux `a_m F` with `F ∈ L²` pairs integrably with an `L²` field. -/
private theorem ljmartA_integrable_flux {U : Set (Vec d)} {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) {F G : Vec d → Vec d}
    (hF : ∀ i, MemLp (fun x ↦ F x i) 2 (volume.restrict U))
    (hG : ∀ i, MemLp (fun x ↦ G x i) 2 (volume.restrict U)) :
    (∀ i, MemLp (fun x ↦ matVecMul (a x) (F x) i) 2 (volume.restrict U)) ∧
      IntegrableOn (fun x ↦ vecDot (matVecMul (a x) (F x)) (G x)) U := by
  have h : ∀ i, MemLp (fun x ↦ matVecMul (a x) (F x) i) 2 (volume.restrict U) := fun i ↦ by
    simp only [matVecMul]
    exact memLp_finsetSum _ fun j _ ↦ (ha.1 i j).fun_mul (hF j)
  refine ⟨h, ?_⟩
  simp only [vecDot]
  exact integrable_finsetSum _ fun i _ ↦ (h i).integrable_mul (hG i)

/-- `∫ ∇φ · a (F - G) = ∫ ∇φ · a F - ∫ ∇φ · a G`. -/
private theorem ljmartA_integral_flux_sub {U : Set (Vec d)} {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) {F G H : Vec d → Vec d}
    (hF : ∀ i, MemLp (fun x ↦ F x i) 2 (volume.restrict U))
    (hG : ∀ i, MemLp (fun x ↦ G x i) 2 (volume.restrict U))
    (hH : ∀ i, MemLp (fun x ↦ H x i) 2 (volume.restrict U)) :
    ∫ x in U, vecDot (matVecMul (a x) (F x - G x)) (H x) =
      (∫ x in U, vecDot (matVecMul (a x) (F x)) (H x)) -
        ∫ x in U, vecDot (matVecMul (a x) (G x)) (H x) := by
  rw [← integral_sub (ljmartA_integrable_flux ha hF hH).2 (ljmartA_integrable_flux ha hG hH).2]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [sub_eq_add_neg, matVecMul_add, matVecMul_neg, vecDot_add_left, vecDot_neg_left,
    ← sub_eq_add_neg]

/-- A difference in `H¹₀`, with its values and gradient. -/
private theorem ljmartA_h10_sub {U : Set (Vec d)} (a b : H10Function U) :
    ∃ c : H10Function U, (∀ x, c.toH1Function.toFun x =
        a.toH1Function.toFun x - b.toH1Function.toFun x) ∧
      ∀ x, c.toH1Function.grad x = a.toH1Function.grad x - b.toH1Function.grad x := by
  refine ⟨a - b, fun x ↦ ?_, fun x ↦ ?_⟩
  · change a.toH1Function.toFun x + (-1 : ℝ) * b.toH1Function.toFun x = _
    ring
  · change a.toH1Function.grad x + (-1 : ℝ) • b.toH1Function.grad x = _
    rw [neg_one_smul, sub_eq_add_neg]

/-- The solution `z ∈ ℓ_ξ² + H¹₀(□_m)` of `-∇·a_m∇z = 0`, written as `q + ψ` with `q = ℓ_ξ²`. -/
private theorem ljmartA_exists_quadratic_datum [NeZero d] (M : ABKModel d) (m : ℤ)
    (ω : ℤ → ShellField d) (q : H1Function (cube (0 : Vec d) m)) :
    ∃ ψ : H10Function (cube (0 : Vec d) m), ∀ φ : H10Function (cube (0 : Vec d) m),
      ∫ x in cube (0 : Vec d) m, vecDot (matVecMul (coeffField M.nu m ω x)
        (q.grad x + ψ.toH1Function.grad x)) (φ.toH1Function.grad x) = 0 := by
  have hU := isOpenBoundedConvexDomain_cube_zero (d := d) m
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain (0 : Vec d) m).2.1
  have hflux : MemLp (fun x ↦ matVecMul (coeffField M.nu m ω x) (q.grad x)) 2
      (volume.restrict (cube (0 : Vec d) m)) :=
    MemLp.of_eval (ljmartA_integrable_flux ha q.gradMemL2 q.gradMemL2).1
  let g : VectorL2 (cube (0 : Vec d) m) := hflux.toLp _
  let v := solutionZeroTrace (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω) ha 0 g
  have hv : IsWeakSolution (cube 0 m) (coeffField M.nu m ω) 0 g v :=
    (eq_solution_iff _ (cube_isDomain 0 m) _ ha 0 g v).1 rfl
  obtain ⟨ψ, -, hψ⟩ := ZeroTraceSobolev.exists_h10Function hU v
  refine ⟨ψ, fun φ ↦ ?_⟩
  have hae (χ : H10Function (cube (0 : Vec d) m)) :
      hilbertVectorL2ToVectorL2 χ.toH1Function.gradToHilbertVectorL2
        =ᵐ[volume.restrict (cube 0 m)] χ.toH1Function.grad := by
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 χ.toH1Function.gradToHilbertVectorL2,
      χ.toH1Function.coeFn_gradToHilbertVectorL2] with x h1 h2
    rw [h1, h2]
    rfl
  have h := hv (ZeroTraceSobolev.ofH10Function φ)
  rw [← hψ, ZeroTraceSobolev.gradient_ofH10Function] at h
  have h1 : ∫ x in cube (0 : Vec d) m, vecDot (matVecMul (coeffField M.nu m ω x)
        ((0 : Vec d) + hilbertVectorL2ToVectorL2 ψ.toH1Function.gradToHilbertVectorL2 x))
        (hilbertVectorL2ToVectorL2 φ.toH1Function.gradToHilbertVectorL2 x) =
      ∫ x in cube (0 : Vec d) m, vecDot (matVecMul (coeffField M.nu m ω x)
        (ψ.toH1Function.grad x)) (φ.toH1Function.grad x) := by
    refine integral_congr_ae ?_
    filter_upwards [hae ψ, hae φ] with x h2 h3
    rw [h2, h3, zero_add]
  have h4 : ∫ x in cube (0 : Vec d) m, vecDot (g x)
        (hilbertVectorL2ToVectorL2 φ.toH1Function.gradToHilbertVectorL2 x) =
      ∫ x in cube (0 : Vec d) m, vecDot (matVecMul (coeffField M.nu m ω x) (q.grad x))
        (φ.toH1Function.grad x) := by
    refine integral_congr_ae ?_
    filter_upwards [hflux.coeFn_toLp, hae φ] with x h2 h3
    rw [show g x = matVecMul (coeffField M.nu m ω x) (q.grad x) from h2, h3]
  rw [h1, h4] at h
  have hadd : ∫ x in cube (0 : Vec d) m, vecDot (matVecMul (coeffField M.nu m ω x)
        (q.grad x + ψ.toH1Function.grad x)) (φ.toH1Function.grad x) =
      (∫ x in cube (0 : Vec d) m, vecDot (matVecMul (coeffField M.nu m ω x) (q.grad x))
          (φ.toH1Function.grad x)) +
        ∫ x in cube (0 : Vec d) m, vecDot (matVecMul (coeffField M.nu m ω x)
          (ψ.toH1Function.grad x)) (φ.toH1Function.grad x) := by
    rw [← integral_add (ljmartA_integrable_flux ha q.gradMemL2 φ.toH1Function.gradMemL2).2
      (ljmartA_integrable_flux ha ψ.toH1Function.gradMemL2 φ.toH1Function.gradMemL2).2]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [matVecMul_add, vecDot_add_left])
  rw [hadd, h, add_neg_cancel]

/-- **Step 2 of Proposition 4.4(d)** (07:53): for bounded continuous `f₀`, the correction
`E = w - u²` of the solution `w ∈ ℓ_ξ² + H¹₀(□_m)` of `-∇·a_m∇w = -f₀` is continuous and vanishes
off `□_m`, `u² + E` satisfies the Dynkin identity, and `‖E‖_{L¹} ≤ C ‖2ν|∇u|² - f₀‖_{L¹}`, with
`C` independent of `f₀`. -/
theorem ljmartA_source [NeZero d] (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d)
    (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) (ξ : Vec d) :
    let U : Set (Vec d) := cube 0 m
    let u : Vec d → ℝ := continuousSolution M m ξ ω
    let g : Vec d → Vec d := solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0
    let L := cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f₀ : Vec d →ᵇ ℝ, ∃ E : Vec d → ℝ, Continuous E ∧ (∀ x ∉ U, E x = 0) ∧
      (∀ x ∈ U, ∀ t : ℝ≥0,
        ∫ p, (u (p (stoppedTime U t p)) ^ 2 + E (p (stoppedTime U t p))) ∂(L x).toMeasure =
          u x ^ 2 + E x +
            ∫ p, (∫ s in Ico (0 : ℝ) (stoppedTime U t p), f₀ (p s.toNNReal)) ∂(L x).toMeasure) ∧
      ∫ x in U, |E x| ≤ C * ∫ x in U, |2 * M.nu * vecNormSq (g x) - f₀ x| := by
  intro U u g L
  have hU := isOpenBoundedConvexDomain_cube_zero (d := d) m
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain (0 : Vec d) m).2.1
  have hUm : MeasurableSet U := hU.isOpen.measurableSet
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 (cube_isDomain (0 : Vec d) m).2.1.measure_lt_top.ne
  have hQ : U = openCube 0 ((3 : ℝ) ^ m) := IntermittentField.ivcell_cube_eq_openCube 0 m
  obtain ⟨C₀, -, hload⟩ := ljmartA_load hd hγ M m hω
  obtain ⟨C, hC0, hload'⟩ := ljmartA_load hd hγ M m (ljnegs_mem_omegaReg hω)
  refine ⟨C, hC0, fun f₀ ↦ ?_⟩
  obtain ⟨hc, hoff, hae⟩ := Paths.isContinuousRep_continuousSolution M m ξ ω
  -- `z = u² - ℓ_ξ²`, `q = ℓ_ξ²`, `ψ` the correction of `q`, `h` the zero-datum part
  obtain ⟨z, hz, hzg⟩ := Sobolev.ljsq_exists_h10_sq_sub M m ξ ω
  obtain ⟨u2, hu2, hu2g⟩ := Sobolev.ljsq_exists_h1_sq M m ξ ω
  set q : H1Function U := u2 - z.toH1Function with hqdef
  have hq : ∀ x, q.toFun x = vecDot ξ x ^ 2 := fun x ↦ by
    rw [hqdef, H1Function.sub_toFun, hu2, hz]
    ring
  obtain ⟨ψ, hψ⟩ := ljmartA_exists_quadratic_datum M m ω q
  obtain ⟨h, hh, -⟩ := hload f₀
  set w : H1Function U := q + ψ.toH1Function - h.toH1Function with hwdef
  have hw : ∀ φ : H10Function U, ∫ x in U, vecDot (matVecMul (coeffField M.nu m ω x) (w.grad x))
      (φ.toH1Function.grad x) = -∫ x in U, f₀ x * φ.toH1Function.toFun x := by
    intro φ
    have hqψ : ∀ i, MemLp (fun x ↦ (q.grad x + ψ.toH1Function.grad x) i) 2 (volume.restrict U) :=
      fun i ↦ (q.gradMemL2 i).add (ψ.toH1Function.gradMemL2 i)
    have hwg : w.grad = fun x ↦ q.grad x + ψ.toH1Function.grad x - h.toH1Function.grad x := by
      funext x
      rw [hwdef, H1Function.sub_grad, H1Function.add_grad]
    rw [hwg, ljmartA_integral_flux_sub ha hqψ h.toH1Function.gradMemL2 φ.toH1Function.gradMemL2,
      hψ φ, hh.2 φ, zero_sub]
  obtain ⟨v, hv⟩ := ljmartA_h10_sub ψ h
  have hwv : ∀ x, w.toFun x = vecDot ξ x ^ 2 + v.toH1Function.toFun x := fun x ↦ by
    rw [hwdef, H1Function.sub_toFun]
    change q.toFun x + ψ.toH1Function.toFun x - h.toH1Function.toFun x = _
    rw [hq, hv.1]
    ring
  -- the Dirichlet representative of `w` and its martingale
  have key : ∃ W : Vec d → ℝ, Continuous W ∧ (∀ x ∉ U, W x = vecDot ξ x ^ 2) ∧
      (∀ᵐ x ∂volume.restrict U, W x = w.toFun x) ∧ ∀ x ∈ U, ∀ t : ℝ≥0,
        ∫ p, (W (p (stoppedTime U t p)) +
          ∫ s in Ico (0 : ℝ) (stoppedTime U t p), -f₀ (p s.toNNReal)) ∂(L x).toMeasure = W x := by
    have hcd : ContDiff ℝ (⊤ : ℕ∞) fun y : Vec d ↦ vecDot ξ y ^ 2 := by
      unfold vecDot
      fun_prop
    have key : ∀ (Q : Set (Vec d)), Q = openCube 0 ((3 : ℝ) ^ m) →
        ∀ (w : H1Function Q) (v : H10Function Q),
        (∀ x, w.toFun x = vecDot ξ x ^ 2 + v.toH1Function.toFun x) →
        (∀ φ : H10Function Q, ∫ x in Q, vecDot (matVecMul (coeffField M.nu m ω x) (w.grad x))
          (φ.toH1Function.grad x) = -∫ x in Q, f₀ x * φ.toH1Function.toFun x) →
        ∃ W : Vec d → ℝ, Continuous W ∧ (∀ x ∉ Q, W x = vecDot ξ x ^ 2) ∧
          (∀ᵐ x ∂volume.restrict Q, W x = w.toFun x) ∧ ∀ x ∈ Q, ∀ t : ℝ≥0,
            ∫ p, (W (p (stoppedTime Q t p)) +
              ∫ s in Ico (0 : ℝ) (stoppedTime Q t p), -f₀ (p s.toNNReal)) ∂(L x).toMeasure =
              W x := by
      classical
      rintro Q rfl w v hwv hw
      let f' : openCube (0 : Vec d) ((3 : ℝ) ^ m) →ᵇ ℝ :=
        (-f₀).compContinuous ⟨Subtype.val, continuous_subtype_val⟩
      have hQm : MeasurableSet (openCube (0 : Vec d) ((3 : ℝ) ^ m)) := hQ ▸ hUm
      have : IsFiniteMeasure (volume.restrict (openCube (0 : Vec d) ((3 : ℝ) ^ m))) := hQ ▸ this
      have hsrc : (fun x ↦ if hx : x ∈ openCube (0 : Vec d) ((3 : ℝ) ^ m) then f' ⟨x, hx⟩ else 0)
          =ᵐ[volume.restrict (openCube (0 : Vec d) ((3 : ℝ) ^ m))] fun x ↦ -f₀ x :=
        (ae_restrict_mem hQm).mono fun x hx ↦ by
          simp only [dite_eq_left hx]
          rfl
      have hweak : IsScalarForcedWeakSolution (coeffField M.nu m ω).toFun
          (openCube 0 ((3 : ℝ) ^ m))
          (fun x ↦ if hx : x ∈ openCube (0 : Vec d) ((3 : ℝ) ^ m) then f' ⟨x, hx⟩ else 0) w := by
        refine ⟨(memLp_congr_ae hsrc).2 ((-f₀).memLp_top.mono_exponent le_top), fun φ ↦ ?_⟩
        rw [hw φ, ← integral_neg]
        refine integral_congr_ae ?_
        filter_upwards [hsrc] with x hx
        rw [hx, neg_mul]
      obtain ⟨W, hWc, hWg, hWw, hdyn⟩ := ljdir_axis hd hγ M m hω 0 (r := (3 : ℝ) ^ m)
        (by positivity) f' (fun y ↦ vecDot ξ y ^ 2) hcd w ⟨v, ae_of_all _ hwv⟩ hweak
      refine ⟨W, hWc, hWg, hWw, fun x hx t ↦ ?_⟩
      have hmart := (hdyn x hx).2
      have hconst := hmart.setIntegral_eq (i := 0) (j := t) zero_le MeasurableSet.univ
      simp only [setIntegral_univ] at hconst
      have h0 : ∀ p : ContinuousPath (Vec d),
          stoppedTime (openCube 0 ((3 : ℝ) ^ m)) 0 p = 0 := fun p ↦ by simp [stoppedTime]
      have hstart : ∫ p, W (p 0) ∂(L x).toMeasure = W x := by
        rw [integral_congr_ae (g := fun _ ↦ W x)
          ((ljmartA_ae_start hd hγ _ m hω x).mono fun p hp ↦ congrArg W hp)]
        simp
      simp only [h0, NNReal.coe_zero, Ico_self, setIntegral_empty, add_zero] at hconst
      rw [hstart] at hconst
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun p ↦ congrArg _ ?_)) hconst.symm
      refine setIntegral_congr_fun measurableSet_Ico fun s hs ↦ ?_
      have hmem : p s.toNNReal ∈ openCube (0 : Vec d) ((3 : ℝ) ^ m) :=
        ljmartA_mem_of_lt_stoppedTime ((Real.toNNReal_lt_iff_lt_coe hs.1).2 hs.2)
      simp only [dite_eq_left hmem]
      rfl
    exact key U hQ w v hwv hw
  obtain ⟨W, hWc, hWg, hWw, hdyn⟩ := key
  refine ⟨fun x ↦ W x - u x ^ 2, hWc.sub (hc.pow 2), fun x hx ↦ ?_, fun x hx t ↦ ?_, ?_⟩
  · dsimp only
    rw [hWg x hx, show u x = vecDot ξ x from hoff x hx, sub_self]
  · -- the Dynkin identity
    have hUo : IsOpen U := hU.isOpen
    obtain ⟨B, hB⟩ := (cube_isDomain (0 : Vec d) m).2.1.isCompact_closure
      |>.exists_bound_of_continuousOn hWc.continuousOn
    have hmem : ∀ᵐ p ∂(L x).toMeasure, p (stoppedTime U t p) ∈ closure U :=
      (ljmartA_ae_start hd hγ _ m hω x).mono fun p hp ↦
        ljmartA_stopped_mem_closure (hp.symm ▸ hx) t
    have hWi : Integrable (fun p : ContinuousPath (Vec d) ↦ W (p (stoppedTime U t p)))
        (L x).toMeasure :=
      Integrable.of_bound (hWc.measurable.comp
        (Paths.measurable_eval_stoppedTime hUo t)).aestronglyMeasurable B
        (hmem.mono fun p hp ↦ hB _ hp)
    have hJi : Integrable (fun p : ContinuousPath (Vec d) ↦
        ∫ s in Ico (0 : ℝ) (stoppedTime U t p), f₀ (p s.toNNReal)) (L x).toMeasure := by
      have hJm := (ljdir_stronglyAdapted hUo (V := 0) measurable_const f₀.continuous.measurable
        t).mono (ContinuousPath.canonicalFiltration.le t)
      simp only [Pi.zero_apply, zero_add] at hJm
      refine Integrable.of_bound hJm.aestronglyMeasurable (‖f₀‖ * t) (ae_of_all _ fun p ↦ ?_)
      refine (norm_setIntegral_le_of_norm_le_const measure_Ico_lt_top
        fun s _ ↦ f₀.norm_coe_le_norm _).trans ?_
      rw [Real.volume_real_Ico_of_le (NNReal.coe_nonneg _), sub_zero]
      exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (ljdir_stoppedTime_le _ t p))
        (norm_nonneg _)
    have h := hdyn x hx t
    simp only [integral_neg] at h
    have h2 := integral_add hWi hJi.neg
    simp only [Pi.neg_apply] at h2
    rw [h2, integral_neg, ← sub_eq_add_neg, sub_eq_iff_eq_add] at h
    simp only [add_sub_cancel]
    exact h
  · -- the duality bound
    set E : Vec d → ℝ := fun x ↦ W x - u x ^ 2 with hE
    have hEc : Continuous E := hWc.sub (hc.pow 2)
    obtain ⟨e, he⟩ := ljmartA_h10_sub v z
    have heE : ∀ᵐ x ∂volume.restrict U, e.toH1Function.toFun x = E x := by
      filter_upwards [hWw] with x hx
      simp only [hE]
      rw [he.1, hz, hx, hwv]
      change _ = _ - continuousSolution M m ξ ω x ^ 2
      ring
    have heg : ∀ x, e.toH1Function.grad x = w.grad x - u2.grad x := fun x ↦ by
      rw [he.2, hv.2, hwdef, H1Function.sub_grad, H1Function.add_grad, hqdef, H1Function.sub_grad]
      funext i
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
    have hf : Integrable (fun x ↦ 2 * M.nu * vecNormSq (g x)) (volume.restrict U) :=
      Sobolev.ljsq_integrable_dissipation M m ξ ω
    have hf₀ : Integrable (fun x ↦ f₀ x) (volume.restrict U) := f₀.integrable _
    set I : ℝ := ∫ x in U, |2 * M.nu * vecNormSq (g x) - f₀ x| with hI
    have hEi : Integrable (fun x ↦ |E x|) (volume.restrict U) := by
      obtain ⟨B, hB⟩ := (cube_isDomain (0 : Vec d) m).2.1.isCompact_closure
        |>.exists_bound_of_continuousOn hEc.continuousOn
      exact Integrable.of_bound hEc.abs.aestronglyMeasurable B
        ((ae_restrict_mem hUm).mono fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          exact hB x (subset_closure hx))
    have hbound : ∀ δ : ℝ, 0 < δ → ∫ x in U, |E x| ≤ C * I + δ * volume.real U := by
      intro δ hδ
      have hpos : ∀ x, 0 < |E x| + δ := fun x ↦ add_pos_of_nonneg_of_pos (abs_nonneg _) hδ
      have hφ1 : ∀ x, ‖E x / (|E x| + δ)‖ ≤ 1 := fun x ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (hpos x), div_le_one (hpos x)]
        exact le_add_of_nonneg_right hδ.le
      let φ : Vec d →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x ↦ E x / (|E x| + δ))
        (hEc.div (hEc.abs.add continuous_const) fun x ↦ (hpos x).ne') 1 hφ1
      have hφn : ‖φ‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).2 hφ1
      obtain ⟨ζ, hζ, hζb⟩ := hload' φ
      have hζC : ∀ᵐ x ∂volume.restrict U, |ζ.toH1Function.toFun x| ≤ C :=
        hζb.mono fun x hx ↦ hx.trans (mul_le_of_le_one_left hC0 hφn)
      -- test the equation of `ζ` with `e`, and that of `e` with `ζ`
      have h1 : ∫ x in U, φ x * e.toH1Function.toFun x =
          ∫ x in U, vecDot (matVecMul (coeffField M.nu m ω x) (e.toH1Function.grad x))
            (ζ.toH1Function.grad x) := by
        refine (hζ.2 e).symm.trans (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
        dsimp only
        rw [ljnegs_coeffField, vecDot_comm]
        exact vecDot_matVecMul_transpose _ _ _
      obtain ⟨-, hB, hsq⟩ := Sobolev.ljsq_diff_square M m ξ ω ζ hζC
      have h2 : ∫ x in U, vecDot (matVecMul (coeffField M.nu m ω x) (u2.grad x))
            (ζ.toH1Function.grad x) =
          -∫ x in U, 2 * M.nu * vecNormSq (g x) * ζ.toH1Function.toFun x := by
        rw [hu2g]
        exact hsq
      have h3 : ∫ x in U, vecDot (matVecMul (coeffField M.nu m ω x) (e.toH1Function.grad x))
            (ζ.toH1Function.grad x) =
          ∫ x in U, (2 * M.nu * vecNormSq (g x) - f₀ x) * ζ.toH1Function.toFun x := by
        simp only [heg]
        rw [ljmartA_integral_flux_sub ha w.gradMemL2 u2.gradMemL2 ζ.toH1Function.gradMemL2,
          hw ζ, h2]
        have hζ₀ : Integrable (fun x ↦ f₀ x * ζ.toH1Function.toFun x) (volume.restrict U) :=
          hf₀.mul_bdd (c := C) ζ.toH1Function.memL2.aestronglyMeasurable hζC
        simp only [sub_mul]
        rw [integral_sub hB hζ₀]
        ring
      have h4 : ∫ x in U, (2 * M.nu * vecNormSq (g x) - f₀ x) * ζ.toH1Function.toFun x ≤ C * I := by
        rw [hI, ← integral_const_mul]
        refine (le_abs_self _).trans ?_
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (((hf.sub hf₀).abs).const_mul C) ?_
        filter_upwards [hζC] with x hx
        rw [Real.norm_eq_abs, abs_mul, mul_comm C]
        exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
      have h5 : ∫ x in U, |E x| - δ ≤ ∫ x in U, φ x * e.toH1Function.toFun x := by
        refine integral_mono_ae (hEi.sub (integrable_const δ))
          ((e.toH1Function.memL2.integrable one_le_two).bdd_mul
            φ.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ φ.norm_coe_le_norm x)) ?_
        filter_upwards [heE] with x hx
        change |E x| - δ ≤ E x / (|E x| + δ) * e.toH1Function.toFun x
        rw [hx, div_mul_eq_mul_div, le_div_iff₀ (hpos x), ← abs_mul_abs_self (E x)]
        nlinarith [sq_nonneg δ]
      rw [integral_sub hEi (integrable_const δ), integral_const, measureReal_restrict_apply_univ,
        smul_eq_mul, mul_comm (volume.real U), h1, h3] at h5
      linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hv0 : (0 : ℝ) ≤ volume.real U := measureReal_nonneg
    refine (hbound (ε / (volume.real U + 1)) (by positivity)).trans (add_le_add le_rfl ?_)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

end LagrangianIntermittency.Process
