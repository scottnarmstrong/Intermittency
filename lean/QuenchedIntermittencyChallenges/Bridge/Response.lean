module
public import QuenchedIntermittencyChallenges.AS.Vocabulary
public import QuenchedIntermittencyChallenges.Bridge.SharedDefs
public import IntermittentField.Frozen.Defs.IsShellResponseC1
public import IntermittentField.Frozen.Defs.secondVariation
public import IntermittentField.Frozen.Defs.shellResponseGrad
public import IntermittentField.Frozen.Defs.unitShell
import AnomalousScaling.Fresh.Inner.Dilation
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Exports.ABKCellP3
import AnomalousScaling.Exports.HomogenizationP3

/-! # Responses of single shells -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise Pointwise

namespace IntermittencyChallenge
noncomputable section

namespace Bridge

open Algsuperdiff.Frozen.Assumptions (ShellField)
open Algsuperdiff.Section3 (ABKModel)

variable {d : ℕ} {P : Measure (Env d)} {γ cstar ν : ℝ}

open Homogenization DivergenceFormProcess.Form Algsuperdiff.Section3
open IntermittentField (shellResponse shellResponseGrad l2OnUnitCube)

abbrev responseCube (d : ℕ) := AnomalousScaling.cube (0 : Vec d) 0

abbrev traceGrad {U : Set (Vec d)} (z : ZeroTraceSobolev U) : Vec d → Vec d :=
  hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z)

private abbrev responseTrace [NeZero d] (F : Vec d → Vec d) : ZeroTraceSobolev (responseCube d) :=
  AnomalousScaling.solutionZeroTrace (responseCube d) (AnomalousScaling.cube_isDomain 0 0)
    (fun _ ↦ (1 : ℝ) • (1 : Mat d)) (AnomalousScaling.const_isUniformlyElliptic one_pos _)
    0 (l2OnUnitCube F)

private theorem response_value [NeZero d] (F : Vec d → Vec d) :
    shellResponse F = ⇑(ZeroTraceSobolev.toL2 (responseTrace F)) := by
  funext x
  simp only [shellResponse, AnomalousScaling.TwoLevel.solutionFun, vecDot, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero, zero_add]

private theorem response_grad [NeZero d] (F : Vec d → Vec d) :
    shellResponseGrad F = traceGrad (responseTrace F) := by
  funext x
  simp only [shellResponseGrad, AnomalousScaling.solutionGrad, zero_add]

private theorem response_trace_iff [NeZero d] (F : Vec d → Vec d)
    (z : ZeroTraceSobolev (responseCube d)) :
    z = responseTrace F ↔ ∀ v : ZeroTraceSobolev (responseCube d),
      (∫ x in responseCube d, traceGrad z x ⬝ᵥ traceGrad v x) =
        -(∫ x in responseCube d, l2OnUnitCube F x ⬝ᵥ traceGrad v x) := by
  change z = AnomalousScaling.solutionZeroTrace _ _ _ _ _ _ ↔ _
  rw [AnomalousScaling.eq_solution_iff]
  have h (y : Vec d) : matVecMul ((1 : ℝ) • (1 : Mat d)) y = y := by
    rw [one_smul]
    exact Matrix.one_mulVec y
  simp only [AnomalousScaling.IsWeakSolution, zero_add, h]
  rfl

private theorem response_datum_ae {F : Vec d → Vec d}
    (hF : MemLp F 2 (volume.restrict (responseCube d))) :
    ⇑(l2OnUnitCube F) =ᵐ[volume.restrict (responseCube d)] F := by
  unfold l2OnUnitCube
  rw [dite_eq_left hF]
  exact hF.coeFn_toLp

theorem response_trace_grad_ae {U : Set (Vec d)} (u : H10Function U) :
    traceGrad (ZeroTraceSobolev.ofH10Function u) =ᵐ[volume.restrict U] u.toH1Function.grad := by
  unfold traceGrad
  rw [ZeroTraceSobolev.gradient_ofH10Function]
  filter_upwards [coeFn_hilbertVectorL2ToVectorL2 u.toH1Function.gradToHilbertVectorL2,
    u.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hy
  rw [hx, hy]
  rfl

theorem response_trace_rep [NeZero d] (z : ZeroTraceSobolev (responseCube d)) :
    ∃ u : H10Function (responseCube d),
      u.toH1Function.toFun =ᵐ[volume.restrict (responseCube d)] ⇑(ZeroTraceSobolev.toL2 z) ∧
      u.toH1Function.grad =ᵐ[volume.restrict (responseCube d)] traceGrad z := by
  obtain ⟨u, hv, hg⟩ := ZeroTraceSobolev.exists_h10Function
    (AnomalousScaling.compare_cube_domain (0 : Vec d) 0).1 z
  have heq : ZeroTraceSobolev.ofH10Function u = z := ZeroTraceSobolev.ext hv hg
  refine ⟨u, ?_, ?_⟩
  · rw [← hv]
    exact u.toH1Function.coeFn_toScalarL2.symm
  · rw [← heq]
    exact (response_trace_grad_ae u).symm

private theorem response_H10_congr {U : Set (Vec d)} {u v : Vec d → ℝ} {D E : Vec d → Vec d}
    (huv : u =ᵐ[volume.restrict U] v) (hDE : D =ᵐ[volume.restrict U] E)
    (h : IsH10 U u D) : IsH10 U v E := by
  obtain ⟨hu, hD, φ, hφ, hval, hgrad⟩ := h
  refine ⟨hu.ae_eq huv, fun i ↦ (hD i).ae_eq (hDE.fun_comp (· i)), φ, hφ,
    hval.congr fun n ↦ eLpNorm_congr_ae ?_,
    fun i ↦ (hgrad i).congr fun n ↦ eLpNorm_congr_ae ?_⟩
  · filter_upwards [huv] with x hx
    rw [hx]
  · filter_upwards [hDE] with x hx
    rw [hx]

private theorem response_test_pairing {U : Set (Vec d)} {G : Vec d → Vec d}
    (hG : MemLp G 2 (volume.restrict U))
    (h : ∀ φ, IsTest U φ → ∫ x in U, G x ⬝ᵥ grad φ x = 0)
    (u : H10Function U) : ∫ x in U, G x ⬝ᵥ u.toH1Function.grad x = 0 := by
  have hφ (n : ℕ) : IsTest U (u.approx n) :=
    ⟨u.approx_smooth n, u.approx_hasCompactSupport n, u.approx_support_subset n⟩
  have hφL2 (n : ℕ) (i : Fin d) : MemLp (fun x ↦ grad (u.approx n) x i) 2 (volume.restrict U) :=
    (((u.approx_smooth n).continuous_fderiv (by norm_num)).clm_apply
      continuous_const |>.memLp_of_hasCompactSupport
        ((u.approx_hasCompactSupport n).fderiv_apply (𝕜 := ℝ) _)).restrict _
  have hcoord := memLp_pi_iff.1 hG
  have heq {D : Vec d → Vec d} (hD : ∀ i, MemLp (fun x ↦ D x i) 2 (volume.restrict U)) :
      (∫ x in U, G x ⬝ᵥ D x) = ∑ i, ∫ x in U, D x i * G x i := by
    simp only [dotProduct, mul_comm (G _ _)]
    exact integral_finsetSum _ fun i _ ↦ (hD i).integrable_mul (hcoord i)
  have hlim := tendsto_finsetSum Finset.univ fun i _ ↦
    tendsto_setIntegral_mul_of_tendsto_eLpNorm_two (hcoord i) (fun n ↦ hφL2 n i)
      (u.toH1Function.gradMemL2 i) (u.tendsto_approx_grad i)
  rw [← heq u.toH1Function.gradMemL2] at hlim
  have hzero : Tendsto (fun n : ℕ ↦ ∑ i, ∫ x in U, grad (u.approx n) x i * G x i)
      atTop (𝓝 (0 : ℝ)) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [← heq (hφL2 n), h _ (hφ n)]
  exact tendsto_nhds_unique hlim hzero

theorem isResponse_shell [NeZero d] {F : Vec d → Vec d}
    (hF : MemLp F 2 (volume.restrict (responseCube d))) :
    IsResponse F (shellResponse F, shellResponseGrad F) := by
  obtain ⟨u, hu, hg⟩ := response_trace_rep (responseTrace F)
  unfold IsResponse
  rw [cube_eq]
  have hU := (AnomalousScaling.cube_isDomain (0 : Vec d) 0).1
  refine ⟨response_H10_congr (hu.trans (response_value F ▸ EventuallyEq.rfl))
    (hg.trans (response_grad F ▸ EventuallyEq.rfl)) ((isH10_iff hU).2 ⟨u, rfl, rfl⟩), ?_⟩
  intro φ hφ
  let t := H1Function.ofContDiff hU (hφ.1.of_le (by simp)) hφ.2.1
  let v : H10Function (responseCube d) :=
    { toH1Function := t
      approx := fun _ ↦ φ
      approx_smooth := fun _ ↦ hφ.1
      approx_hasCompactSupport := fun _ ↦ hφ.2.1
      approx_support_subset := fun _ ↦ hφ.2.2
      tendsto_approx := by change Tendsto (fun _ : ℕ ↦ eLpNorm (fun x ↦ φ x - φ x) 2 _) _ _; simp
      tendsto_approx_grad := fun i ↦ by
        change Tendsto (fun _ : ℕ ↦ eLpNorm (fun x ↦ grad φ x i - grad φ x i) 2 _) _ _
        simp }
  let w := ZeroTraceSobolev.ofH10Function v
  have ht : traceGrad w =ᵐ[volume.restrict (responseCube d)] grad φ := response_trace_grad_ae v
  have hweak := (response_trace_iff F (responseTrace F)).1 rfl w
  rw [← response_grad F] at hweak
  have hweak' : (∫ x in responseCube d, shellResponseGrad F x ⬝ᵥ grad φ x) =
      -(∫ x in responseCube d, F x ⬝ᵥ grad φ x) := by
    refine (integral_congr_ae ?_).trans (hweak.trans (congrArg Neg.neg (integral_congr_ae ?_)))
    · filter_upwards [ht] with x hx
      rw [hx]
    · filter_upwards [response_datum_ae hF, ht] with x hx hy
      rw [hx, hy]
  have hm : MemLp (grad φ) 2 (volume.restrict (responseCube d)) :=
    memLp_pi_iff.2 t.gradMemL2
  have hi {G : Vec d → Vec d} (hG : MemLp G 2 (volume.restrict (responseCube d))) :
      Integrable (fun x ↦ G x ⬝ᵥ grad φ x) (volume.restrict (responseCube d)) :=
    integrable_finsetSum _ fun i _ ↦ (memLp_pi_iff.1 hG i).integrable_mul (memLp_pi_iff.1 hm i)
  simp only [add_dotProduct]
  rw [integral_add (hi (response_grad F ▸ Lp.memLp _)) (hi hF), hweak', neg_add_cancel]

theorem IsResponse.ae_eq_shell [NeZero d] {F : Vec d → Vec d}
    (hF : MemLp F 2 (volume.restrict (responseCube d))) {s} (hs : IsResponse F s) :
    s.1 =ᵐ[volume.restrict (responseCube d)] shellResponse F ∧
      s.2 =ᵐ[volume.restrict (responseCube d)] shellResponseGrad F := by
  unfold IsResponse at hs
  rw [cube_eq] at hs
  obtain ⟨u, hu, hg⟩ := (isH10_iff (AnomalousScaling.cube_isDomain (0 : Vec d) 0).1).1 hs.1
  let z := ZeroTraceSobolev.ofH10Function u
  have hgrad := response_trace_grad_ae u
  rw [hg] at hgrad
  have hG : MemLp (fun x ↦ s.2 x + F x) 2 (volume.restrict (responseCube d)) :=
    (memLp_pi_iff.2 hs.1.2.1).add hF
  have hz : z = responseTrace F := (response_trace_iff F z).2 (by
    intro w
    obtain ⟨v, -, hv⟩ := response_trace_rep w
    have hzero := response_test_pairing hG hs.2 v
    have hzero' : (∫ x in responseCube d, (traceGrad z x + l2OnUnitCube F x) ⬝ᵥ traceGrad w x) = 0 := by
      refine (integral_congr_ae ?_).trans hzero
      filter_upwards [hgrad, response_datum_ae hF, hv] with x hx hy hvx
      rw [hx, hy, hvx]
    have hi (G : VectorL2 (responseCube d)) :
        Integrable (fun x ↦ G x ⬝ᵥ traceGrad w x) (volume.restrict (responseCube d)) :=
      integrable_finsetSum _ fun i _ ↦
        (memLp_pi_iff.1 (Lp.memLp G) i).integrable_mul (memLp_pi_iff.1 (Lp.memLp _) i)
    simp only [add_dotProduct] at hzero'
    rw [integral_add (hi _) (hi _)] at hzero'
    linarith)
  constructor
  · rw [response_value, ← hz, ZeroTraceSobolev.toL2_ofH10Function, ← hu]
    exact u.toH1Function.coeFn_toScalarL2.symm
  · rw [response_grad, ← hz]
    exact hgrad.symm

private def flipIf (k : ℤ) (b : Bool) (ω : Env d) : Env d :=
  if b then flipShell k ω else ω

private theorem envEquiv_flipIf (k : ℤ) (b : Bool) (ω : Env d) :
    envEquiv (flipIf k b ω) =
      Function.update (envEquiv ω) k (if b then ShellField.negate (envEquiv ω k) else envEquiv ω k) := by
  classical
  cases b
  · simp [flipIf, Function.update_eq_self]
  · funext j
    apply ShellField.ext
    intro x
    by_cases hj : j = k
    · subst j
      simp only [flipIf, ite_true, Function.update_self, envEquiv_apply,
        ShellField.negate_apply, flipShell]
    · simp [flipIf, flipShell, Function.update_of_ne hj, envEquiv_apply]

private theorem lowerTailGood_flipIf {ω : Env d} (hω : Cutoff.LowerTailGood (envEquiv ω))
    (k : ℤ) (b : Bool) : Cutoff.LowerTailGood (envEquiv (flipIf k b ω)) := by
  intro l m
  obtain ⟨C, hC⟩ := hω l m
  refine ⟨C, fun q ↦ ?_⟩
  have heq (j : ℤ) : Cutoff.localCubeControl l (envEquiv (flipIf k b ω) j) =
      Cutoff.localCubeControl l (envEquiv ω j) := by
    rw [envEquiv_flipIf]
    by_cases hj : j = k
    · subst j
      cases b <;> simp [Cutoff.localCubeControl_negate]
    · rw [Function.update_of_ne hj]
  simpa only [Cutoff.lowerTailPartialSum, heq] using hC q

private theorem envEquiv_flipPair (m : ℤ) (k₀ k₁ : ℕ) (hk : k₀ < k₁)
    (b₀ b₁ : Bool) (ω : Env d) :
    envEquiv (flipIf (m - k₁) b₁ (flipIf (m - k₀) b₀ ω)) =
      IntermittentField.flipShells m k₀ k₁ b₀ b₁ (envEquiv ω) := by
  have hne : m - (k₁ : ℤ) ≠ m - (k₀ : ℤ) := by omega
  rw [envEquiv_flipIf, envEquiv_flipIf, IntermittentField.flipShells, Function.update_of_ne hne]

private theorem response_coeffField_eq {ω : Env d} (hω : Cutoff.LowerTailGood (envEquiv ω))
    (ν : ℝ) (m : ℤ) :
    (AnomalousScaling.coeffField ν m (envEquiv ω) : Vec d → Mat d) = coeffField ν m ω := by
  funext x
  have hs : Summable fun r : ℕ ↦ ω (m - r) x := Pi.summable.2 fun i ↦ Pi.summable.2 fun j ↦
    summable_entry ⟨envEquiv ω, hω⟩ m x i j
  unfold AnomalousScaling.coeffField
  rw [dite_eq_left hω, Cutoff.coefficientCutoff_apply, coeffField]
  congr 1
  ext i j
  rw [Cutoff.cutoff_apply_entry]
  exact (Pi.hasSum.1 (Pi.hasSum.1 hs.hasSum i) j).tsum_eq

private theorem response_gradMatrix_ae [NeZero d] {ω : Env d}
    (hω : Cutoff.LowerTailGood (envEquiv ω)) (hν : 0 < ν) (m : ℤ) :
    gradMatrix ν m ω =ᵐ[volume.restrict (AnomalousScaling.cube 0 m)]
      IntermittentField.gradMatrix hν m (envEquiv ω) := by
  let U := AnomalousScaling.cube (0 : Vec d) m
  let hU := AnomalousScaling.cube_isDomain (0 : Vec d) m
  let a := AnomalousScaling.coeffField ν m (envEquiv ω)
  let ha := AnomalousScaling.coeffField_isUniformlyElliptic hν m (envEquiv ω) hU.2.1
  have h (k : Fin d) : (solution (cube 0 m) (coeffField ν m ω) (Pi.single k 1)).2
      =ᵐ[volume.restrict U] AnomalousScaling.solutionGrad U hU a ha (Pi.single k 1) 0 := by
    rw [cube_eq, ← response_coeffField_eq hω ν m]
    exact (IsSolution.ae_eq hU ha (isSolution_solution hU ha (Pi.single k 1))).2
  filter_upwards [ae_all_iff.2 h] with x hx
  ext i k
  exact congrFun (hx k) i

theorem response_dilation (m : ℤ) :
    Measure.QuasiMeasurePreserving (fun x : Vec d ↦ (3 : ℝ) ^ m • x)
      (volume.restrict (cube 0 0)) (volume.restrict (AnomalousScaling.cube 0 m)) := by
  let r : ℝ := (3 : ℝ) ^ m
  have hr : r ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hc : r • AnomalousScaling.cube (0 : Vec d) 0 = AnomalousScaling.cube 0 m := by
    simpa only [zero_add] using (AnomalousScaling.Fresh.zero_cube_dilation (d := d) 0 m).symm
  let e := Homeomorph.smulOfNeZero (α := Vec d) r hr
  have hpre : e ⁻¹' AnomalousScaling.cube (0 : Vec d) m = AnomalousScaling.cube 0 0 := by
    rw [← hc]
    ext x
    exact Set.smul_mem_smul_set_iff₀ hr _ x
  refine ⟨measurable_const_smul r, ?_⟩
  rw [cube_eq]
  have hmap := e.measurableEmbedding.restrict_map (volume : Measure (Vec d))
    (AnomalousScaling.cube 0 m)
  rw [hpre] at hmap
  change _ = (volume.restrict (AnomalousScaling.cube 0 0)).map (fun x : Vec d ↦ r • x) at hmap
  rw [← hmap]
  change ((volume.map fun x : Vec d ↦ r • x).restrict _) ≪ _
  rw [Measure.map_addHaar_smul volume hr, Measure.restrict_smul]
  exact Measure.smul_absolutelyContinuous

section
variable (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hν : 0 < ν)
  (hP : IsShellModel P γ cstar)
include hd hγ hc hν hP

omit hd hγ hc hν hP in
theorem responseGrad_ae_eq [NeZero d] (F : Vec d → Vec d)
    (hF : MemLp F 2 (volume.restrict (AnomalousScaling.cube (0 : Vec d) 0))) :
    responseGrad F =ᵐ[volume.restrict (cube 0 0)] IntermittentField.shellResponseGrad F := by
  rw [cube_eq]
  exact (IsResponse.ae_eq_shell hF
    (Classical.epsilon_spec (p := IsResponse F) ⟨_, isResponse_shell hF⟩)).2

omit hd hγ hc hν hP in
theorem isC1Response_iff [NeZero d] (F : Vec d → Vec d)
    (hF : MemLp F 2 (volume.restrict (AnomalousScaling.cube (0 : Vec d) 0))) (v : Vec d → ℝ) :
    IsC1Response F v ↔ IntermittentField.IsShellResponseC1 F v := by
  unfold IsC1Response IntermittentField.IsShellResponseC1
  rw [cube_eq]
  refine ⟨fun ⟨hcont, hout, D, hD⟩ ↦ ⟨hcont, (IsResponse.ae_eq_shell hF hD).1, hout⟩,
    fun ⟨hcont, hv, hout⟩ ↦ ⟨hcont, hout, shellResponseGrad F, ?_⟩⟩
  have hs := isResponse_shell hF
  exact ⟨response_H10_congr ((cube_eq (0 : Vec d) 0).symm ▸ hv.symm)
    EventuallyEq.rfl hs.1, hs.2⟩

theorem ae_secondVariation [NeZero d] (m : ℤ) (k₀ k₁ : ℕ) (hk : k₀ < k₁) : ∀ᵐ ω ∂P,
    ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0), secondVariation ν m k₀ k₁ ω x =
      IntermittentField.secondVariation hν m k₀ k₁ (envEquiv ω) x := by
  filter_upwards [ae_of_lib hd hγ hc hν hP (Cutoff.ae_lowerTailGood _)] with ω hω
  have hpair (b₀ b₁ : Bool) :
      ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0),
        gradMatrix ν m (flipIf (m - k₁) b₁ (flipIf (m - k₀) b₀ ω)) ((3 : ℝ) ^ m • x) =
        IntermittentField.gradMatrix hν m (IntermittentField.flipShells m k₀ k₁ b₀ b₁ (envEquiv ω))
          ((3 : ℝ) ^ m • x) := by
    rw [← envEquiv_flipPair m k₀ k₁ hk]
    exact (response_dilation m).ae (response_gradMatrix_ae
      (lowerTailGood_flipIf (lowerTailGood_flipIf hω _ _) _ _) hν m)
  filter_upwards [hpair false false, hpair false true, hpair true false, hpair true true]
    with x h₀₀ h₀₁ h₁₀ h₁₁
  simp only [flipIf, Bool.false_eq_true, ite_false, ite_true] at h₀₀ h₀₁ h₁₀ h₁₁
  simp only [secondVariation, IntermittentField.secondVariation, h₀₀, h₀₁, h₁₀, h₁₁]

end

end Bridge

end
end IntermittencyChallenge
end
