module
public import QuenchedIntermittencyChallenges.Bridge.Sigma
public import QuenchedIntermittencyChallenges.Bridge.Path
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFn
public import LagrangianIntermittency.Frozen.Defs.lagExpect
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFn
public import LagrangianIntermittency.Frozen.Defs.lagStructureFn
import LagrangianIntermittency.Process.Duality.Occupation

/-! # Quenched and annealed path observables -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise

namespace IntermittencyChallenge
noncomputable section

namespace Bridge

open Algsuperdiff.Frozen.Assumptions (ShellField)
open Algsuperdiff.Section3 (ABKModel)

variable {d : ℕ} {P : Measure (Env d)} {γ cstar ν : ℝ}

section
variable (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hν : 0 < ν)
  (hP : IsShellModel P γ cstar)
include hd hγ hc hν hP

private theorem diffusion_ae_eq (hγ' : 0 < γ ∧ γ ≤ 1 / 32) (m : ℤ) :
    ∀ᵐ ω ∂P, diffusion ν m ω = fun x ↦
      (LagrangianIntermittency.cutoffDiffusion hd hγ' ⟨ν, hν⟩ m (envEquiv ω) x).toMeasure := by
  filter_upwards [ae_isDiffusion_iff hd hγ hc hν hP hγ' m] with ω hω
  exact (hω _).mp (Classical.epsilon_spec ⟨_, (hω _).mpr rfl⟩)

private theorem diffusiveTime_eq (n : ℤ) : diffusiveTime P ν n =
    (LagrangianIntermittency.diffusiveTime (toModel hd hγ hc hν hP) n).toNNReal := by
  rw [diffusiveTime, effectiveDiffusivity_eq hd hγ hc hν hP]
  rfl

private theorem lintegral_model (F : (ℤ → ShellField d) → ℝ≥0∞) :
    ∫⁻ ω, F ω ∂(toModel hd hγ hc hν hP).P.toMeasure = ∫⁻ ω, F (envEquiv ω) ∂P :=
  lintegral_map_equiv F envEquiv

theorem quenchedLag_inc_ae_eq (hγ' : 0 < γ ∧ γ ≤ 1 / 32) (p : ℝ) (m n : ℤ)
    (ξ : Vec d) : ∀ᵐ ω ∂P, quenchedLag .inc P ν p m n ξ ω =
      LagrangianIntermittency.quenchedLagStructureFn (toModel hd hγ hc hν hP) hd hγ'
        p m n ξ (envEquiv ω) := by
  filter_upwards [diffusion_ae_eq hd hγ hc hν hP hγ' m,
    ae_continuousSolution hd hγ hc hν hP m] with ω hL hu
  have hval : PathObs.inc.val ν p m ξ (diffusiveTime P ν n) ω = fun w ↦
      ENNReal.ofReal (|pathIncrement (cube 0 m) (continuousSolution ν m ξ ω)
        (diffusiveTime P ν n) w| ^ p) := rfl
  rw [quenchedLag, hval, LagrangianIntermittency.quenchedLagStructureFn,
    hL, hu ξ, diffusiveTime_eq hd hγ hc hν hP, cube_eq, cube_eq]
  rfl

theorem quenchedLag_max_ae_eq (hγ' : 0 < γ ∧ γ ≤ 1 / 32) (p : ℝ) (m n : ℤ)
    (ξ : Vec d) : ∀ᵐ ω ∂P, quenchedLag .max P ν p m n ξ ω =
      LagrangianIntermittency.quenchedLagMaxStructureFn (toModel hd hγ hc hν hP) hd hγ'
        p m n ξ (envEquiv ω) := by
  filter_upwards [diffusion_ae_eq hd hγ hc hν hP hγ' m,
    ae_continuousSolution hd hγ hc hν hP m] with ω hL hu
  have hval : PathObs.max.val ν p m ξ (diffusiveTime P ν n) ω = fun w ↦
      pathMaxIncrement (cube 0 m) (continuousSolution ν m ξ ω) (diffusiveTime P ν n) w ^ p := rfl
  rw [quenchedLag, hval, LagrangianIntermittency.quenchedLagMaxStructureFn,
    hL, hu ξ, diffusiveTime_eq hd hγ hc hν hP, cube_eq, cube_eq]
  rfl

theorem quenchedLag_diss_ae_eq (hγ' : 0 < γ ∧ γ ≤ 1 / 32) (p : ℝ) (m n : ℤ)
    (ξ : Vec d) : ∀ᵐ ω ∂P, quenchedLag .diss P ν p m n ξ ω =
      LagrangianIntermittency.quenchedLagDissipationFn (toModel hd hγ hc hν hP) hd hγ'
        p m n ξ (envEquiv ω) := by
  let : NeZero d := ⟨by omega⟩
  filter_upwards [diffusion_ae_eq hd hγ hc hν hP hγ' m,
    ae_coeffField hd hγ hc hP, ae_mem_omegaReg hd hγ hc hν hP hγ'.2] with ω hL ha hreg
  have hval : PathObs.diss.val ν p m ξ (diffusiveTime P ν n) ω = fun w ↦
      pathDissipation (cube 0 m) ν (solution (cube 0 m) (coeffField ν m ω) ξ).2
        (diffusiveTime P ν n) w ^ (p / 2) := rfl
  rw [quenchedLag, hval, LagrangianIntermittency.quenchedLagDissipationFn,
    hL, diffusiveTime_eq hd hγ hc hν hP, cube_eq, cube_eq, ← funext (ha ν m)]
  unfold startAverage LagrangianIntermittency.startAverage
  congr 1
  let Q := AnomalousScaling.cube (0 : Vec d) m
  let a := AnomalousScaling.coeffField ν m (envEquiv ω)
  have hQ := AnomalousScaling.cube_isDomain (0 : Vec d) m
  have ha := AnomalousScaling.coeffField_isUniformlyElliptic hν m (envEquiv ω) hQ.2.1
  let g := AnomalousScaling.solutionGrad Q hQ a ha ξ 0
  have hg : (solution Q a ξ).2 =ᵐ[volume.restrict Q] g :=
    (IsSolution.ae_eq hQ ha (isSolution_solution hQ ha ξ)).2
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hg)
  let φ : Vec d → ℝ≥0∞ := N.indicator 1
  have hφ : Measurable φ := measurable_const.indicator hNm
  have hφ0 : ∀ᵐ x ∂volume.restrict Q, φ x = 0 := by
    have havoid : ∀ᵐ x ∂volume.restrict Q, x ∉ N :=
      ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hN0)
    exact havoid.mono fun _ hx ↦ Set.indicator_of_notMem hx _
  have hcube : Q = SpontaneousStochasticity.openCube 0 ((3 : ℝ) ^ m) := by
    change AnomalousScaling.cube (0 : Vec d) m = _
    rw [← cube_eq]
    ext x
    simp only [cube, SpontaneousStochasticity.openCube, Set.mem_ofPred_eq, Set.mem_pi,
      Set.mem_univ, true_implies, Set.mem_Ioo, Pi.zero_apply, zero_sub, zero_add, sub_zero, abs_lt]
  let t := (LagrangianIntermittency.diffusiveTime (toModel hd hγ hc hν hP) n).toNNReal
  have hocc := LagrangianIntermittency.Process.ljdual_null hd hγ' (toModel hd hγ hc hν hP)
    m hreg 0 (show (0 : ℝ) < 3 ^ m by positivity) φ hφ (hcube ▸ hφ0) t
  rw [← hcube] at hocc
  refine lintegral_congr_ae ?_
  have hinner : AnomalousScaling.cube (0 : Vec d) (m - 2) ⊆ Q := by
    change AnomalousScaling.cube (0 : Vec d) (m - 2) ⊆ AnomalousScaling.cube 0 m
    rw [← cube_eq, ← cube_eq]
    intro x hx i
    exact (hx i).trans_le (div_le_div_of_nonneg_right
      (zpow_le_zpow_right₀ (by norm_num) (show m - 2 ≤ m by omega)) (by norm_num))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hinner hocc] with x hx
  refine lintegral_congr_ae (hx.mono fun w hw ↦ ?_)
  apply congrArg (fun A : ℝ≥0∞ ↦ A ^ (p / 2))
  change pathDissipation Q ν (solution Q a ξ).2 t w =
    LagrangianIntermittency.pathDissipation Q ν g t w
  have hstop : stoppedTime Q t w = LagrangianIntermittency.stoppedTime Q t w := rfl
  unfold pathDissipation LagrangianIntermittency.pathDissipation
  rw [hstop]
  have hsub : Set.Ico (0 : ℝ) (LagrangianIntermittency.stoppedTime Q t w) ⊆
      {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < MarkovProcess.ContinuousPath.exitTime Q w} := by
    rintro s ⟨hs, hsT⟩
    refine ⟨hs, ?_⟩
    have hlt := ENNReal.coe_lt_coe.mpr (Real.toNNReal_lt_iff_lt_coe hs |>.mpr hsT)
    rw [LagrangianIntermittency.stoppedTime, ENNReal.coe_toNNReal
      (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))] at hlt
    exact hlt.trans_le (min_le_right _ _)
  have hzero : (∫⁻ s in Set.Ico (0 : ℝ) (LagrangianIntermittency.stoppedTime Q t w),
      φ (w s.toNNReal)) = 0 :=
    nonpos_iff_eq_zero.mp ((lintegral_mono_set hsub).trans_eq hw.2)
  refine lintegral_congr_ae ?_
  filter_upwards [(lintegral_eq_zero_iff
    (hφ.comp (w.continuous.comp continuous_real_toNNReal).measurable)).mp hzero] with s hs
  have heq : (solution Q a ξ).2 (w s.toNNReal) = g (w s.toNNReal) := by
    by_contra hne
    have hm := hN (show w s.toNNReal ∈ {y | (solution Q a ξ).2 y ≠ g y} from hne)
    change φ (w s.toNNReal) = 0 at hs
    exact one_ne_zero ((Set.indicator_of_mem hm (1 : Vec d → ℝ≥0∞)).symm.trans hs)
  rw [heq, ← Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq]
  rfl

theorem quenchedLagExpect_ae_eq (hγ' : 0 < γ ∧ γ ≤ 1 / 32) (m : ℤ)
    (G : (ℤ → ShellField d) → Path d → ℝ≥0∞) :
    ∀ᵐ ω ∂P, startAverage (diffusion ν m ω) (cube 0 (m - 2)) (G (envEquiv ω)) =
      LagrangianIntermittency.startAverage
        (LagrangianIntermittency.cutoffDiffusion hd hγ' ⟨ν, hν⟩ m (envEquiv ω))
        (AnomalousScaling.cube 0 (m - 2)) (G (envEquiv ω)) := by
  filter_upwards [diffusion_ae_eq hd hγ hc hν hP hγ' m] with ω hL
  rw [hL, cube_eq]
  rfl

theorem lag_inc_eq (hγ' : 0 < γ ∧ γ ≤ 1 / 32) (p : ℝ) (m n : ℤ) (ξ : Vec d) :
    lag .inc P ν p m n ξ =
      LagrangianIntermittency.lagStructureFn (toModel hd hγ hc hν hP) hd hγ' p m n ξ := by
  rw [lag, LagrangianIntermittency.lagStructureFn, lintegral_model hd hγ hc hν hP]
  exact lintegral_congr_ae (quenchedLag_inc_ae_eq hd hγ hc hν hP hγ' p m n ξ)

theorem lag_max_eq (hγ' : 0 < γ ∧ γ ≤ 1 / 32) (p : ℝ) (m n : ℤ) (ξ : Vec d) :
    lag .max P ν p m n ξ =
      LagrangianIntermittency.lagMaxStructureFn (toModel hd hγ hc hν hP) hd hγ' p m n ξ := by
  rw [lag, LagrangianIntermittency.lagMaxStructureFn, lintegral_model hd hγ hc hν hP]
  exact lintegral_congr_ae (quenchedLag_max_ae_eq hd hγ hc hν hP hγ' p m n ξ)

/-- `∇u` is only a class: the occupation measure of the killed path is absolutely continuous. -/
theorem lag_diss_eq (hγ' : 0 < γ ∧ γ ≤ 1 / 32) (p : ℝ) (m n : ℤ) (ξ : Vec d) :
    lag .diss P ν p m n ξ =
      LagrangianIntermittency.lagDissipationFn (toModel hd hγ hc hν hP) hd hγ' p m n ξ := by
  rw [lag, LagrangianIntermittency.lagDissipationFn, lintegral_model hd hγ hc hν hP]
  exact lintegral_congr_ae (quenchedLag_diss_ae_eq hd hγ hc hν hP hγ' p m n ξ)

theorem lagExpect_eq (hγ' : 0 < γ ∧ γ ≤ 1 / 32) (m : ℤ)
    (G : (ℤ → ShellField d) → Path d → ℝ≥0∞) :
    lagExpect P ν m (fun ω ↦ G (envEquiv ω)) =
      LagrangianIntermittency.lagExpect (toModel hd hγ hc hν hP) hd hγ' m G := by
  rw [lagExpect, LagrangianIntermittency.lagExpect, lintegral_model hd hγ hc hν hP]
  exact lintegral_congr_ae (quenchedLagExpect_ae_eq hd hγ hc hν hP hγ' m G)

end

end Bridge

end
end IntermittencyChallenge
end
