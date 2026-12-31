module
public import QuenchedIntermittencyChallenges.«LAG-AE».Vocabulary
public import QuenchedIntermittencyChallenges.Bridge.AS
import QuenchedIntermittencyChallenges.Bridge.Cells
import QuenchedIntermittencyChallenges.Bridge.Lag
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Genealogy.Descent.Average
import LagrangianIntermittency.Process.Duality.Occupation
import LagrangianIntermittency.Similarity.Ratios.Third
import LagrangianIntermittency.Similarity.Ratios.Measurable
import IntermittentField.Exponents.Dimension.Sphere
import LagrangianIntermittency.Frozen.existsUnique_isContinuousRep_cube
import LagrangianIntermittency.Frozen.lagStructureFn_two_comparable
import LagrangianIntermittency.Frozen.lagStructureFn_molecular
import LagrangianIntermittency.Frozen.lagMaxStructureFn_fixed_upper
import LagrangianIntermittency.Frozen.lagStructureFn_axis_lower
import LagrangianIntermittency.Frozen.lagMaxStructureFn_quenched_limsup
import LagrangianIntermittency.Frozen.lagStructureFn_two_near_two
import LagrangianIntermittency.Frozen.log_structureFn_ess
import LagrangianIntermittency.Frozen.tendsto_ess_ratio
import LagrangianIntermittency.Frozen.lagFlatness_log
import LagrangianIntermittency.Frozen.log_dissipation_moment_sub_le
import LagrangianIntermittency.Frozen.tendsto_share_intense
import LagrangianIntermittency.Frozen.pointwiseGradMoment_peclet
import LagrangianIntermittency.Frozen.quenchedExponent_floor
import LagrangianIntermittency.Frozen.quenchedExponent_range
import LagrangianIntermittency.Frozen.face_increment_moment
import LagrangianIntermittency.Frozen.refined_similarity_cell
import LagrangianIntermittency.Frozen.annealedExponent_floor
import LagrangianIntermittency.Frozen.wings_fixed_gradient
import LagrangianIntermittency.Frozen.wings_fixed_dissipation
import LagrangianIntermittency.Frozen.wings_fixed_pathIncrement
import LagrangianIntermittency.Frozen.wings_fixed_pathMaxIncrement
import LagrangianIntermittency.Frozen.wings_fixed_pathDissipation
import LagrangianIntermittency.Frozen.wings_joint_gradient
import LagrangianIntermittency.Frozen.wings_joint_dissipation
import LagrangianIntermittency.Frozen.wings_joint_pathIncrement
import LagrangianIntermittency.Frozen.wings_joint_pathMaxIncrement
import LagrangianIntermittency.Frozen.wings_joint_pathDissipation

public import AnomalousScaling.Frozen.Defs.cellAvg
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.dissipation
public import LagrangianIntermittency.Frozen.Defs.lagStructureFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagFlatness
public import LagrangianIntermittency.Frozen.Defs.quenchedExponent
public import LagrangianIntermittency.Frozen.Defs.annealedExponent

/-! # Transport lemmas for LAG-AE -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise

namespace IntermittencyChallenge
noncomputable section
open Bridge
variable {d : ℕ}

theorem lagae_quarter {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1 / 32) :
    0 < γ ∧ γ ≤ 1 / 4 :=
  ⟨hγ, hγ'.trans (by norm_num)⟩

theorem lagae_vecNorm_eq (x : Vec d) : Homogenization.Book.Ch02.vecNorm x = vnorm x := rfl

theorem lagae_avg_eq (n k : ℤ) (f : (Fin d → ℤ) → ℝ) :
    avg (cells d n k) f = AnomalousScaling.cellAvg (AnomalousScaling.cellIndex d n k)
      (fun z ↦ f z) := by
  rw [cells_eq, avg, AnomalousScaling.cellAvg, Nat.card_coe_set_eq, finsum_set_coe_eq_finsum_mem]

theorem lagae_cell_subset {m n : ℤ} (hm : n + 2 ≤ m)
    {z : Fin d → ℤ} (hz : z ∈ cells d n (m - 2)) :
    cube (latticePt n z) n ⊆ cube (0 : Vec d) m := by
  rw [cells_eq] at hz
  have hz' : z - 0 ∈ AnomalousScaling.cellIndex d n (m - 2) := by simpa only [sub_zero]
  have hzero : (3 : ℝ) ^ n • (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by
    ext i
    simp
  rw [cube_eq, cube_eq, ← hzero]
  exact AnomalousScaling.cell_subset_cube hm hz'

section
variable {P : Measure (Env d)} {γ cstar ν : ℝ}
variable (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hν : 0 < ν)
  (hP : IsShellModel P γ cstar)
include hd hγ hc hν hP

local notation "M" => toModel hd hγ hc hν hP

theorem lagae_time_eq (n : ℤ) :
    (diffusiveTime P ν n : ℝ) = LagrangianIntermittency.diffusiveTime M n := by
  rw [diffusiveTime, effectiveDiffusivity_eq hd hγ hc hν hP]
  exact Real.coe_toNNReal _ (div_nonneg (by positivity)
    (isEffectiveDiffusivity_sigmaBar hd hγ hc hν hP n).1.le)

theorem lagae_lagAvg_inc_eq (hγ' : 0 < γ ∧ γ ≤ 1 / 32) (p : ℝ) (m n : ℤ) :
    lagAvg .inc P ν p m n = LagrangianIntermittency.lagStructureFnAvg M hd hγ' p m n := by
  unfold lagAvg LagrangianIntermittency.lagStructureFnAvg
  congr 1
  funext ξ
  exact lag_inc_eq hd hγ hc hν hP hγ' p m n _

theorem lagae_lagAvg_max_eq (hγ' : 0 < γ ∧ γ ≤ 1 / 32) (p : ℝ) (m n : ℤ) :
    lagAvg .max P ν p m n = LagrangianIntermittency.lagMaxStructureFnAvg M hd hγ' p m n := by
  unfold lagAvg LagrangianIntermittency.lagMaxStructureFnAvg
  congr 1
  funext ξ
  exact lag_max_eq hd hγ hc hν hP hγ' p m n _

theorem lagae_lagAvg_diss_eq (hγ' : 0 < γ ∧ γ ≤ 1 / 32) (p : ℝ) (m n : ℤ) :
    lagAvg .diss P ν p m n = LagrangianIntermittency.lagDissipationFnAvg M hd hγ' p m n := by
  unfold lagAvg LagrangianIntermittency.lagDissipationFnAvg
  congr 1
  funext ξ
  exact lag_diss_eq hd hγ hc hν hP hγ' p m n _

theorem lagae_flatness_eq (hγ' : 0 < γ ∧ γ ≤ 1 / 32) (p : ℝ) (m n : ℤ) :
    lagFlatness P ν p m n = LagrangianIntermittency.lagFlatness M hd hγ' p m n := by
  simp only [lagFlatness, LagrangianIntermittency.lagFlatness, lagae_lagAvg_inc_eq hd hγ hc hν hP hγ']

private theorem ae_cellGradientSum (p : ℝ) (m n : ℤ) (hm : n + 2 ≤ m) (ξ : Vec d) :
    ∀ᵐ ω ∂P, cellGradientSum ν p m n ξ ω = LagrangianIntermittency.cellGradientSum M p m n ξ
      (envEquiv ω) := by
  let : NeZero d := ⟨by omega⟩
  filter_upwards [ae_cellMatrix hd hγ hc hν hP] with ω hω
  unfold cellGradientSum LagrangianIntermittency.cellGradientSum
  rw [lagae_avg_eq]
  unfold AnomalousScaling.cellAvg
  congr 1
  apply finsum_congr
  intro z
  dsimp only
  have hz : (z : Fin d → ℤ) ∈ cells d n (m - 2) := (cells_eq n (m - 2)).symm ▸ z.2
  rw [hω m _ (lagae_cell_subset hm hz), cube_eq]
  rfl

theorem lagae_ae_quenchedExponent :
    ∀ᵐ ω ∂P, ∀ (p : ℝ) (n : ℤ) (ξ : Vec d), quenchedExponent ν p n ξ ω =
      LagrangianIntermittency.quenchedExponent M p n ξ (envEquiv ω) := by
  let : NeZero d := ⟨by omega⟩
  filter_upwards [ae_cellMatrix hd hγ hc hν hP] with ω hω p n ξ
  unfold quenchedExponent LagrangianIntermittency.quenchedExponent
  apply Filter.liminf_congr
  filter_upwards [eventually_ge_atTop (n + 2)] with m hm
  congr 1
  apply congrArg Neg.neg
  apply congrArg ENNReal.log
  apply congrArg ENNReal.ofReal
  unfold cellGradientSum LagrangianIntermittency.cellGradientSum
  rw [lagae_avg_eq]
  unfold AnomalousScaling.cellAvg
  congr 1
  apply finsum_congr
  intro z
  dsimp only
  have hz : (z : Fin d → ℤ) ∈ cells d n (m - 2) := (cells_eq n (m - 2)).symm ▸ z.2
  rw [hω m _ (lagae_cell_subset hm hz), cube_eq]
  rfl

theorem lagae_annealedExponent_eq (p : ℝ) (n : ℤ) (ξ : Vec d) :
    annealedExponent P ν p n ξ = LagrangianIntermittency.annealedExponent M p n ξ := by
  unfold annealedExponent LagrangianIntermittency.annealedExponent
  apply Filter.liminf_congr
  filter_upwards [eventually_ge_atTop (n + 2)] with m hm
  have hmap : (M).P.toMeasure = P.map envEquiv := rfl
  rw [hmap, lintegral_map_equiv]
  rw [lintegral_congr_ae ((ae_cellGradientSum hd hγ hc hν hP p m n hm ξ).mono
    fun _ h ↦ congrArg ENNReal.ofReal h)]

private theorem ae_dissRatio (m n : ℤ) (hm : n + 2 ≤ m) (ξ : Vec d) :
    ∀ᵐ ω ∂P, ∀ z ∈ cells d n (m - 2), cellDissipationRatio P ν m n ξ z ω =
      LagrangianIntermittency.dissipation M m (AnomalousScaling.cube (latticePt n z) n) ξ
        (envEquiv ω) / AnomalousScaling.sigmaBar M m := by
  filter_upwards [ae_dissipation hd hγ hc hν hP] with ω hω z hz
  unfold cellDissipationRatio
  rw [effectiveDiffusivity_eq hd hγ hc hν hP, hω m _ ξ (lagae_cell_subset hm hz), cube_eq]

theorem lagae_dissRatio_integral_eq (m n : ℤ) (hm : n + 2 ≤ m) (ξ : Vec d) (f : ℝ → ℝ) :
    (∫⁻ ω, ENNReal.ofReal (avg (cells d n (m - 2)) fun z ↦ f (cellDissipationRatio P ν m n ξ z ω)) ∂P) =
    ∫⁻ ω, ENNReal.ofReal (AnomalousScaling.cellAvg (AnomalousScaling.cellIndex d n (m - 2)) fun z ↦
      f (LagrangianIntermittency.dissipation M m (AnomalousScaling.cube (latticePt n z) n) ξ ω /
        AnomalousScaling.sigmaBar M m)) ∂(M).P.toMeasure := by
  have hmap : (M).P.toMeasure = P.map envEquiv := rfl
  rw [hmap, lintegral_map_equiv]
  apply lintegral_congr_ae
  filter_upwards [ae_dissRatio hd hγ hc hν hP m n hm ξ] with ω hω
  rw [lagae_avg_eq]
  congr 1
  unfold AnomalousScaling.cellAvg
  congr 1
  apply finsum_congr
  intro z
  dsimp only
  have hz : (z : Fin d → ℤ) ∈ cells d n (m - 2) := (cells_eq n (m - 2)).symm ▸ z.2
  rw [hω z hz]


end

section
variable {P : Measure (Env d)} {γ cstar ν : ℝ}
variable (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hν : 0 < ν)
  (hP : IsShellModel P γ cstar)
include hd hγ hc hν hP

local notation "M" => toModel hd hγ hc hν hP

private theorem diffusion_eq_ae (hγ' : 0 < γ ∧ γ ≤ 1 / 32) (m : ℤ) :
    ∀ᵐ ω ∂P, diffusion ν m ω = fun x ↦
      (LagrangianIntermittency.cutoffDiffusion hd hγ' ⟨ν, hν⟩ m (envEquiv ω) x).toMeasure := by
  filter_upwards [ae_isDiffusion_iff hd hγ hc hν hP hγ' m] with ω hω
  exact (hω _).mp (Classical.epsilon_spec ⟨_, (hω _).mpr rfl⟩)

private theorem ae_pathDissipation_test [NeZero d] (hγ' : 0 < γ ∧ γ ≤ 1 / 32) (m n : ℤ) :
    ∀ᵐ ω ∂P, ∀ ξ : Vec d, ∀ f : ℝ≥0∞ → ℝ≥0∞,
      startAverage (diffusion ν m ω) (cube 0 (m - 2))
          (fun w ↦ f (pathDissipation (cube 0 m) ν (solution (cube 0 m) (coeffField ν m ω) ξ).2
            (diffusiveTime P ν n) w)) =
        LagrangianIntermittency.startAverage
          (LagrangianIntermittency.cutoffDiffusion hd hγ' ⟨ν, hν⟩ m (envEquiv ω))
          (AnomalousScaling.cube 0 (m - 2)) (fun w ↦ f (LagrangianIntermittency.pathDissipation
            (AnomalousScaling.cube 0 m) ν
            (AnomalousScaling.solutionGrad (AnomalousScaling.cube 0 m) (AnomalousScaling.cube_isDomain 0 m)
              (AnomalousScaling.coeffField ν m (envEquiv ω))
              (AnomalousScaling.coeffField_isUniformlyElliptic hν m (envEquiv ω)
                (AnomalousScaling.cube_isDomain (0 : Vec d) m).2.1) ξ 0)
            (LagrangianIntermittency.diffusiveTime M n).toNNReal w)) := by
  filter_upwards [diffusion_eq_ae hd hγ hc hν hP hγ' m,
    ae_coeffField hd hγ hc hP, ae_mem_omegaReg hd hγ hc hν hP hγ'.2] with ω hL ha hreg
  intro ξ f
  have ht := congrArg Real.toNNReal (lagae_time_eq hd hγ hc hν hP n)
  rw [Real.toNNReal_coe] at ht
  rw [hL, ht, cube_eq, cube_eq, ← funext (ha ν m)]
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
  apply congrArg f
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

end

private def libraryWing (o : WingObs) (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (M : Algsuperdiff.Section3.ABKModel d) (m n : ℤ) (y : ℝ)
    (q : (ℤ → Algsuperdiff.Frozen.Assumptions.ShellField d) × Vec d) : ℝ≥0∞ :=
  letI : NeZero d := ⟨by omega⟩
  let Q := AnomalousScaling.cube (0 : Vec d) m
  let τ := (LagrangianIntermittency.diffusiveTime M n).toNNReal
  let u := LagrangianIntermittency.continuousSolution M m q.2 q.1
  let s := (3 : ℝ) ^ (-n)
  match o with
  | .grad => ENNReal.ofReal (AnomalousScaling.cellAvg (AnomalousScaling.cellIndex d n (m - 2))
      fun z ↦ if y ≤ Homogenization.Book.Ch02.vecNorm (Homogenization.matVecMul
        (IntermittentField.cubeMatrix M.nu_pos m 0 (AnomalousScaling.cube (latticePt n z) n) q.1)
          q.2) then 1 else 0)
  | .cellDiss => ENNReal.ofReal (AnomalousScaling.cellAvg (AnomalousScaling.cellIndex d n (m - 2))
      fun z ↦ if y ≤ LagrangianIntermittency.dissipation M m
          (AnomalousScaling.cube (latticePt n z) n) q.2 q.1 / AnomalousScaling.sigmaBar M m then 1 else 0)
  | .path obs => LagrangianIntermittency.startAverage
      (LagrangianIntermittency.cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m q.1)
      (AnomalousScaling.cube 0 (m - 2)) fun w ↦
        match obs with
        | .inc => if y ≤ s * |LagrangianIntermittency.pathIncrement Q u τ w| then 1 else 0
        | .max => if ENNReal.ofReal y ≤ ENNReal.ofReal s *
            LagrangianIntermittency.pathMaxIncrement Q u τ w then 1 else 0
        | .diss => if ENNReal.ofReal y ≤ LagrangianIntermittency.pathDissipation Q M.nu
            (AnomalousScaling.solutionGrad Q (AnomalousScaling.cube_isDomain 0 m)
              (AnomalousScaling.coeffField M.nu m q.1)
              (AnomalousScaling.coeffField_isUniformlyElliptic M.nu_pos m q.1
                (AnomalousScaling.cube_isDomain (0 : Vec d) m).2.1) q.2 0) τ w /
            ENNReal.ofReal (2 * LagrangianIntermittency.diffusiveTime M n * AnomalousScaling.sigmaBar M m)
          then 1 else 0

section
variable {P : Measure (Env d)} {γ cstar ν : ℝ}
variable (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (hc : 0 < cstar) (hν : 0 < ν)
  (hP : IsShellModel P γ cstar)
include hd hγ hc hν hP

local notation "hq" => lagae_quarter (And.left hγ) (And.right hγ)
local notation "M" => toModel hd hq hc hν hP

private theorem wing_ae_eq (o : WingObs) (m n : ℤ) (hm : n + 2 ≤ m)
    (y : ℝ) (hy : 0 < y) : ∀ᵐ ω ∂P, ∀ ξ : Vec d,
    o.prob P ν m n y (ω, ξ) = libraryWing o hd hγ M m n y (envEquiv ω, ξ) := by
  let : NeZero d := ⟨by omega⟩
  have ht := congrArg Real.toNNReal (lagae_time_eq hd hq hc hν hP n)
  rw [Real.toNNReal_coe] at ht
  cases o with
  | grad =>
    filter_upwards [ae_cellMatrix hd hq hc hν hP] with ω hω ξ
    dsimp [WingObs.prob, libraryWing]
    rw [lagae_avg_eq]
    congr 1
    unfold AnomalousScaling.cellAvg
    congr 1
    apply finsum_congr
    intro z
    dsimp only
    have hz : (z : Fin d → ℤ) ∈ cells d n (m - 2) := (cells_eq n (m - 2)).symm ▸ z.2
    rw [hω m _ (lagae_cell_subset hm hz), cube_eq]
    rfl
  | cellDiss =>
    filter_upwards [ae_dissipation hd hq hc hν hP] with ω hω ξ
    dsimp [WingObs.prob, libraryWing]
    rw [effectiveDiffusivity_eq hd hq hc hν hP, lagae_avg_eq]
    congr 1
    unfold AnomalousScaling.cellAvg
    congr 1
    apply finsum_congr
    intro z
    dsimp only
    have hz : (z : Fin d → ℤ) ∈ cells d n (m - 2) := (cells_eq n (m - 2)).symm ▸ z.2
    rw [hω m _ ξ (lagae_cell_subset hm hz), cube_eq]
    rfl
  | path obs =>
    cases obs with
    | inc =>
      filter_upwards [diffusion_eq_ae hd hq hc hν hP hγ m, ae_continuousSolution hd hq hc hν hP m]
        with ω hL hu ξ
      simp only [WingObs.prob, libraryWing, PathObs.val, Real.rpow_one, hL, hu, ht, cube_eq, Set.indicator]
      congr 1
      funext w
      rw [← ENNReal.ofReal_mul (by positivity)]
      simp only [Set.mem_Ici, ENNReal.ofReal_le_ofReal_iff', not_le.mpr hy, or_false, Pi.one_apply]
      rfl
    | max =>
      filter_upwards [diffusion_eq_ae hd hq hc hν hP hγ m, ae_continuousSolution hd hq hc hν hP m]
        with ω hL hu ξ
      simp only [WingObs.prob, libraryWing, PathObs.val, ENNReal.rpow_one, hL, hu, ht, cube_eq,
        Set.indicator, Set.mem_Ici, Pi.one_apply]
      rfl
    | diss =>
      filter_upwards [ae_pathDissipation_test hd hq hc hν hP hγ m n] with ω hω ξ
      simp only [WingObs.prob, libraryWing, PathObs.val, show (2 : ℝ) / 2 = 1 by norm_num,
        ENNReal.rpow_one, lagae_time_eq hd hq hc hν hP, effectiveDiffusivity_eq hd hq hc hν hP,
        Set.indicator, Set.mem_Ici, Pi.one_apply]
      exact hω ξ (fun A ↦ if ENNReal.ofReal y ≤ A /
        ENNReal.ofReal (2 * LagrangianIntermittency.diffusiveTime M n * AnomalousScaling.sigmaBar M m)
        then 1 else 0)

private theorem wing_transfer (o : WingObs) (m n : ℤ) (hm : n + 2 ≤ m)
    (y : ℝ) (hy : 0 < y) (π : Measure (Vec d)) [IsProbabilityMeasure π]
    (hZ : AEMeasurable (libraryWing o hd hγ M m n y) ((M).P.toMeasure.prod π)) :
    AEMeasurable (o.prob P ν m n y) (P.prod π) ∧
      (∫⁻ q, o.prob P ν m n y q ∂P.prod π) =
        ∫⁻ q, libraryWing o hd hγ M m n y q ∂(M).P.toMeasure.prod π := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let e : Env d × Vec d ≃ᵐ (ℤ → Algsuperdiff.Frozen.Assumptions.ShellField d) × Vec d :=
    envEquiv.prodCongr (MeasurableEquiv.refl (Vec d))
  have he : (M).P.toMeasure.prod π = (P.prod π).map e := by
    change (P.map envEquiv).prod π = _
    calc
      (P.map envEquiv).prod π = (P.map envEquiv).prod (π.map id) := by rw [Measure.map_id]
      _ = (P.prod π).map e := Measure.map_prod_map P π envEquiv.measurable measurable_id
  have hZ' := he ▸ hZ
  have hae : o.prob P ν m n y =ᵐ[P.prod π] libraryWing o hd hγ M m n y ∘ e := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (wing_ae_eq hd hγ hc hν hP o m n hm y hy)] with q h
    exact h q.2
  exact ⟨(hZ'.comp_measurable e.measurable).congr hae.symm,
    (lintegral_congr_ae hae).trans (by rw [he, lintegral_map_equiv]; rfl)⟩

private theorem wing_cell_measurable (o : WingObs) (ho : o = .grad ∨ o = .cellDiss)
    (m n : ℤ) (hm : n + 2 ≤ m) (y : ℝ) (ξ : Vec d) :
    AEMeasurable (fun ω ↦ libraryWing o hd hγ M m n y (ω, ξ)) (M).P.toMeasure := by
  rcases ho with rfl | rfl
  · apply AEMeasurable.ennreal_ofReal
    apply IntermittentField.gndesc_aemeasurable_cellAvg (AnomalousScaling.finite_cellIndex d n (m - 2))
    intro z
    have hz : (z : Fin d → ℤ) ∈ cells d n (m - 2) := (cells_eq n (m - 2)).symm ▸ z.2
    have hsub := lagae_cell_subset hm hz
    rw [cube_eq, cube_eq] at hsub
    have hf := LagrangianIntermittency.liratio_aemeasurable_cubeMatrix_norm M m n (latticePt n z) ξ hsub
    exact AEMeasurable.indicator₀ (aemeasurable_const (b := (1 : ℝ)))
      (nullMeasurableSet_le (f := fun _ ↦ y) aemeasurable_const hf)
  · apply AEMeasurable.ennreal_ofReal
    apply IntermittentField.gndesc_aemeasurable_cellAvg (AnomalousScaling.finite_cellIndex d n (m - 2))
    intro z
    have hz : (z : Fin d → ℤ) ∈ cells d n (m - 2) := (cells_eq n (m - 2)).symm ▸ z.2
    have hsub := lagae_cell_subset hm hz
    rw [cube_eq, cube_eq] at hsub
    have hf := ((LagrangianIntermittency.liratio_measurable_dissipation M m n
      (latticePt n z) ξ hsub).div_const (AnomalousScaling.sigmaBar M m)).aemeasurable (μ := (M).P.toMeasure)
    exact AEMeasurable.indicator₀ (aemeasurable_const (b := (1 : ℝ)))
      (nullMeasurableSet_le (f := fun _ ↦ y) aemeasurable_const hf)

private theorem wing_cell_transfer (o : WingObs) (ho : o = .grad ∨ o = .cellDiss)
    (m n : ℤ) (hm : n + 2 ≤ m) (y : ℝ) (hy : 0 < y) (ξ : Vec d) :
    AEMeasurable (o.prob P ν m n y) (P.prod (Measure.dirac ξ)) ∧
      (∫⁻ q, o.prob P ν m n y q ∂P.prod (Measure.dirac ξ)) =
        ∫⁻ ω, libraryWing o hd hγ M m n y (ω, ξ) ∂(M).P.toMeasure := by
  have hf := wing_cell_measurable hd hγ hc hν hP o ho m n hm y ξ
  have hmap : (M).P.toMeasure.prod (Measure.dirac ξ) =
      (M).P.toMeasure.map (fun ω ↦ (ω, ξ)) := Measure.prod_dirac _
  have hZ : AEMeasurable (libraryWing o hd hγ M m n y) ((M).P.toMeasure.prod (Measure.dirac ξ)) := by
    rw [hmap, (measurableEmbedding_prod_mk_right ξ).aemeasurable_map_iff]
    exact hf
  obtain ⟨ha, he⟩ := wing_transfer hd hγ hc hν hP o m n hm y hy (Measure.dirac ξ) hZ
  refine ⟨ha, he.trans ?_⟩
  rw [hmap]
  exact lintegral_map' (hmap ▸ hZ) ((measurableEmbedding_prod_mk_right (β := ℤ → Algsuperdiff.Frozen.Assumptions.ShellField d) ξ).measurable.aemeasurable)

end

private theorem slopeLaw_probability (hd : 2 ≤ d) (o : PathObs) {π : Measure (Vec d)}
    (hπ : (WingObs.path o).IsSlopeLaw π) : IsProbabilityMeasure π := by
  rcases hπ with h | ⟨i, h | h⟩
  · subst π
    let : IsProbabilityMeasure (sphereProb d) :=
      IntermittentField.Dimension.isProbabilityMeasure_sphereProb (by omega)
    have hm : Measurable (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ ξ.1.ofLp) := by
      fun_prop
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  · subst π
    infer_instance
  · subst π
    infer_instance

private theorem wing_rate_length (x : ℝ) (o : WingObs) (ho : o.isDiss = false) :
    o.rate d x = (x - d / (2 * (d + 2))) ^ 2 / (2 * (1 / (d + 2))) := by
  rw [WingObs.rate, ho]
  simp only [Bool.false_eq_true, ite_false]
  have h : (0 : ℝ) < d + 2 := by positivity
  field_simp

private theorem wing_rate_dissipation (x : ℝ) (o : WingObs) (ho : o.isDiss = true) :
    o.rate d x = (x + 2 * (1 / (d + 2))) ^ 2 / (8 * (1 / (d + 2))) := by
  rw [WingObs.rate, ho]
  simp only [ite_true]
  have h : (0 : ℝ) < d + 2 := by positivity
  field_simp

/-- Theorem 3.1(a), e.A.two. Order-two comparison and the dissipation identity. -/
theorem lagae_lagStructureFn_two_comparable (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ c C γ₁ : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ 0 < γ₁ ∧ γ₁ ≤ 1 / 32 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ →
    ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ n m : ℤ, n + 2 ≤ m → ∀ ξ : Vec d, vnorm ξ = 1 →
      ENNReal.ofReal (c * (diffusiveTime P ν n : ℝ) * effectiveDiffusivity P ν m) ≤ lag .inc P ν 2 m n ξ ∧
      lag .inc P ν 2 m n ξ = lag .diss P ν 2 m n ξ ∧
      lag .inc P ν 2 m n ξ ≤ ENNReal.ofReal (C * (diffusiveTime P ν n : ℝ) * effectiveDiffusivity P ν m) := by
  obtain ⟨c, C, γ₁, hc, hc', hC, hγ₁, hγ₁', h⟩ :=
    LagrangianIntermittency.lagStructureFn_two_comparable d hd cstar hcstar
  refine ⟨c, C, γ₁, hc, hc', hC, hγ₁, hγ₁', ?_⟩
  intro γ hγ hsmall P ν hν hP hrot n m hm ξ hξ
  have hγ' : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hγ, hsmall.trans hγ₁'⟩
  have hq := lagae_quarter hγ hγ'.2
  rw [lag_inc_eq hd hq hcstar.1 hν hP hγ', lag_diss_eq hd hq hcstar.1 hν hP hγ',
    lagae_time_eq hd hq hcstar.1 hν hP, effectiveDiffusivity_eq hd hq hcstar.1 hν hP]
  exact h γ hγ' hsmall _ (isShellModel_toModel hd hq hcstar.1 hν hP)
    (isRotationInvariant_toModel hd hq hcstar.1 hν hP hrot) n m hm ξ (by rwa [lagae_vecNorm_eq])

/-- Corollary 3.3(a). Upper moment bounds for every fixed unit slope. -/
theorem lagae_lagMaxStructureFn_fixed_upper (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ csharp C : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 1 ≤ C ∧
    ∀ R : ℝ, ∃ γR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γR →
    ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ ξ : Vec d, vnorm ξ = 1 →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio ν γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      let H := height ν γ cstar m n
      let Ep := C / blockLength κ γ * growthExponent d p * heightError R H
      let s : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p))
      s * lag .max P ν p m n ξ ≤
          ENNReal.ofReal ((C * Real.sqrt p) ^ p * Real.exp (growthExponent d p * H + Ep)) ∧
        s * lag .diss P ν p m n ξ ≤
          ENNReal.ofReal ((C * p) ^ p * Real.exp (growthExponent d p * H + Ep)) := by
  obtain ⟨csharp, C, hs, hs', hC, h⟩ :=
    LagrangianIntermittency.lagMaxStructureFn_fixed_upper d hd cstar hcstar κ hκ
  refine ⟨csharp, C, hs, hs', hC, fun R ↦ ?_⟩
  obtain ⟨γR, hR, hR', h⟩ := h R
  refine ⟨γR, hR, hR', ?_⟩
  intro γ hγ hsmall P ν hν hP hrot ξ hξ n m hm hmol p hp hp'
  have hγ' : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hγ, hsmall.trans hR'⟩
  have hq := lagae_quarter hγ hγ'.2
  dsimp only
  rw [height_eq ν γ cstar (by omega), lag_max_eq hd hq hcstar.1 hν hP hγ',
    lag_diss_eq hd hq hcstar.1 hν hP hγ']
  exact h γ hγ' hsmall _ (isShellModel_toModel hd hq hcstar.1 hν hP)
    (isRotationInvariant_toModel hd hq hcstar.1 hν hP hrot) ξ (by rwa [lagae_vecNorm_eq]) n m hm hmol p hp hp'

/-- Corollary 3.3(b). Lower moment bounds for signed coordinate slopes. -/
theorem lagae_lagStructureFn_axis_lower (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ csharp c C : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧
    ∀ R : ℝ, ∃ γR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γR →
    ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ (i : Fin d), ∀ ξ ∈ ({Pi.single i 1, -Pi.single i 1} : Set (Vec d)),
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio ν γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      let H := height ν γ cstar m n
      let Ep := C / blockLength κ γ * growthExponent d p * heightError R H
      let s : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p))
      ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
          s * lag .inc P ν p m n ξ ∧
        ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
          s * lag .diss P ν p m n ξ := by
  obtain ⟨csharp, c, C, hs, hs', hc, hc', hC, h⟩ :=
    LagrangianIntermittency.lagStructureFn_axis_lower d hd cstar hcstar κ hκ
  refine ⟨csharp, c, C, hs, hs', hc, hc', hC, fun R ↦ ?_⟩
  obtain ⟨γR, hR, hR', h⟩ := h R
  refine ⟨γR, hR, hR', ?_⟩
  intro γ hγ hsmall P ν hν hP hrot i ξ hξ n m hm hmol p hp hp'
  have hγ' : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hγ, hsmall.trans hR'⟩
  have hq := lagae_quarter hγ hγ'.2
  dsimp only
  rw [height_eq ν γ cstar (by omega), lag_inc_eq hd hq hcstar.1 hν hP hγ',
    lag_diss_eq hd hq hcstar.1 hν hP hγ']
  exact h γ hγ' hsmall _ (isShellModel_toModel hd hq hcstar.1 hν hP)
    (isRotationInvariant_toModel hd hq hcstar.1 hν hP hrot) i ξ hξ n m hm hmol p hp hp'

/-- Corollary 3.3(c), e.A.quenched. Simultaneous almost-sure bounds for all eligible orders and
scales. -/
theorem lagae_lagMaxStructureFn_quenched_limsup (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ csharp C : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 1 ≤ C ∧
    ∀ R : ℝ, ∃ γR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γR →
    ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ ξ : Vec d, vnorm ξ = 1 →
    ∀ᵐ ω ∂P,
      ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ n : ℤ, molecularRatio ν γ cstar (n + 2) ≤ R →
        Filter.limsup (fun m : ℤ ↦
            ENNReal.log (ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p)) *
                quenchedLag .max P ν p m n ξ ω) *
              ((((m - n : ℤ) : ℝ) * Real.log 3)⁻¹ : ℝ)) atTop ≤
          ((γ * growthExponent d p * (1 + C / blockLength κ γ) : ℝ) : EReal) := by
  obtain ⟨csharp, C, hs, hs', hC, h⟩ :=
    LagrangianIntermittency.lagMaxStructureFn_quenched_limsup d hd cstar hcstar κ hκ
  refine ⟨csharp, C, hs, hs', hC, fun R ↦ ?_⟩
  obtain ⟨γR, hR, hR', h⟩ := h R
  refine ⟨γR, hR, hR', ?_⟩
  intro γ hγ hsmall P ν hν hP hrot ξ hξ
  have hγ' : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hγ, hsmall.trans hR'⟩
  have hq := lagae_quarter hγ hγ'.2
  have hlib := h γ hγ' hsmall _ (isShellModel_toModel hd hq hcstar.1 hν hP)
    (isRotationInvariant_toModel hd hq hcstar.1 hν hP hrot) ξ (by rwa [lagae_vecNorm_eq])
  have ham (m : ℤ) := ae_isDiffusion_iff hd hq hcstar.1 hν hP hγ' m
  have hau (m : ℤ) := ae_continuousSolution hd hq hcstar.1 hν hP m
  filter_upwards [ae_of_lib hd hq hcstar.1 hν hP hlib, ae_all_iff.2 ham, ae_all_iff.2 hau]
    with ω hω hL hu p hp hp' n hn
  have heq (m : ℤ) : quenchedLag .max P ν p m n ξ ω =
      LagrangianIntermittency.quenchedLagMaxStructureFn (toModel hd hq hcstar.1 hν hP)
        hd hγ' p m n ξ (envEquiv ω) := by
    have hdiff : diffusion ν m ω = fun x ↦
        (LagrangianIntermittency.cutoffDiffusion hd hγ' ⟨ν, hν⟩ m (envEquiv ω) x).toMeasure :=
      (hL m _).1 (Classical.epsilon_spec ⟨_, (hL m _).2 rfl⟩)
    have htime := congrArg Real.toNNReal (lagae_time_eq hd hq hcstar.1 hν hP n)
    unfold quenchedLag PathObs.val LagrangianIntermittency.quenchedLagMaxStructureFn
    rw [Real.toNNReal_coe] at htime
    rw [hdiff, hu m ξ, htime, cube_eq, cube_eq]
    rfl
  simp only [heq]
  exact hω p hp hp' n hn

/-- Theorem 3.11(a), e.wings.fixed. Fixed-law bounds for all five observables. -/
theorem lagae_wings_fixed (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (o : WingObs) :
    ∃ cflat : ℝ, 0 < cflat ∧ cflat ≤ 1 ∧ ∀ R : ℝ, ∃ γR CR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧ 0 ≤ CR ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γR → ∀ p : ℝ, o.start ≤ p →
    p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ (ν : ℕ → ℝ) (n m : ℕ → ℤ), (∀ N, 0 < ν N) → (∀ N, n N + 2 ≤ m N) →
    (∀ N, molecularRatio (ν N) γ cstar (n N + 2) ≤ R) →
    Tendsto (fun N ↦ height (ν N) γ cstar (m N) (n N)) atTop atTop →
    ∀ π : Measure (Vec d), o.IsSlopeLaw π →
      let H : ℕ → ℝ := fun N ↦ height (ν N) γ cstar (m N) (n N)
      let x : ℝ := o.slope d p
      let Z : ℕ → Env d × Vec d → ℝ≥0∞ := fun N ↦
        o.prob P (ν N) (m N) (n N) (Real.exp (x * H N))
      (∀ N, AEMeasurable (Z N) (P.prod π)) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
        ENNReal.ofReal (Real.exp (H N * (-o.rate d x * (1 + CR / √(blockLength κ γ)) - ε))) ≤
          (∫⁻ q, Z N q ∂P.prod π) ∧ (∫⁻ q, Z N q ∂P.prod π) ≤
        ENNReal.ofReal (Real.exp (H N * (-o.rate d x * (1 - CR / blockLength κ γ) + ε))) := by
  cases o with
  | grad =>
    obtain ⟨cf, hcf, hcf', h⟩ :=
      LagrangianIntermittency.wings_fixed_gradient d hd cstar hcstar κ hκ
    refine ⟨cf, hcf, hcf', fun R ↦ ?_⟩
    obtain ⟨γR, CR, hR, hCR, h⟩ := h R
    refine ⟨min γR (1 / 32), CR, lt_min hR (by norm_num), min_le_right _ _, hCR, ?_⟩
    intro γ hγ hsmall p hp hp' P hP hrot ν n m hν hn hϱ hH π hπ
    have hγ' : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hγ, hsmall.trans (min_le_right _ _)⟩
    have hsmall' := hsmall.trans (min_le_left _ _)
    rcases hπ with ⟨ξ, hξ, rfl⟩
    have hq := lagae_quarter hγ hγ'.2
    let M N := toModel hd hq hcstar.1 (hν N) hP
    let H N := height (ν N) γ cstar (m N) (n N)
    let x : ℝ := (d : ℝ) / (2 * (d + 2)) + (1 / (d + 2)) * p
    have hx : WingObs.grad.slope d p = x := by
      dsimp [WingObs.slope, WingObs.isDiss, x]
      ring_nf
    have hrate := wing_rate_length (d := d) x WingObs.grad rfl
    have hH' (N : ℕ) : H N = IntermittentField.height (M N).nu γ cstar (m N) (n N) :=
      height_eq _ _ _ (by have := hn N; omega)
    have hM N := isShellModel_toModel hd hq hcstar.1 (hν N) hP
    have hRot N := isRotationInvariant_toModel hd hq hcstar.1 (hν N) hP hrot
    have hb := h γ hγ hsmall' p (show 2 ≤ p from hp) hp' M hM hRot
      (fun _ ↦ rfl) m n hn hϱ (hH.congr hH') ξ (by rwa [lagae_vecNorm_eq])
    dsimp only at hb ⊢
    rw [hx]
    change (∀ N, AEMeasurable (_ : Env d × Vec d → ℝ≥0∞) _) ∧ _
    have ht (N : ℕ) := wing_cell_transfer hd hγ' hcstar.1 (hν N) hP
      WingObs.grad (Or.inl rfl) (m N) (n N) (hn N)
      (Real.exp (x * H N)) (Real.exp_pos _) ξ
    refine ⟨fun N ↦ (ht N).1, fun ε hε ↦ ?_⟩
    filter_upwards [hb.1 ε hε, hb.2 ε hε]
      with N hlo hhi
    rw [(ht N).2, hrate]
    simp only [← hH' N] at hlo hhi
    exact ⟨hlo, hhi⟩
  | cellDiss =>
    obtain ⟨cf, hcf, hcf', h⟩ :=
      LagrangianIntermittency.wings_fixed_dissipation d hd cstar hcstar κ hκ
    refine ⟨cf, hcf, hcf', fun R ↦ ?_⟩
    obtain ⟨γR, CR, hR, hCR, h⟩ := h R
    refine ⟨min γR (1 / 32), CR, lt_min hR (by norm_num), min_le_right _ _, hCR, ?_⟩
    intro γ hγ hsmall p hp hp' P hP hrot ν n m hν hn hϱ hH π hπ
    have hγ' : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hγ, hsmall.trans (min_le_right _ _)⟩
    have hsmall' := hsmall.trans (min_le_left _ _)
    rcases hπ with ⟨ξ, hξ, rfl⟩
    have hq := lagae_quarter hγ hγ'.2
    let M N := toModel hd hq hcstar.1 (hν N) hP
    let H N := height (ν N) γ cstar (m N) (n N)
    let x : ℝ := 2 * (1 / ((d : ℝ) + 2)) * (2 * p - 1)
    have hx : WingObs.cellDiss.slope d p = x := by
      dsimp [WingObs.slope, WingObs.isDiss, x]
      ring_nf
    have hrate := wing_rate_dissipation (d := d) x WingObs.cellDiss rfl
    have hH' (N : ℕ) : H N = IntermittentField.height (M N).nu γ cstar (m N) (n N) :=
      height_eq _ _ _ (by have := hn N; omega)
    have hM N := isShellModel_toModel hd hq hcstar.1 (hν N) hP
    have hRot N := isRotationInvariant_toModel hd hq hcstar.1 (hν N) hP hrot
    have hb := h γ hγ hsmall' p (show 1 ≤ p from hp) hp' M hM hRot
      (fun _ ↦ rfl) m n hn hϱ (hH.congr hH') ξ (by rwa [lagae_vecNorm_eq])
    dsimp only at hb ⊢
    rw [hx]
    change (∀ N, AEMeasurable (_ : Env d × Vec d → ℝ≥0∞) _) ∧ _
    have ht (N : ℕ) := wing_cell_transfer hd hγ' hcstar.1 (hν N) hP
      WingObs.cellDiss (Or.inr rfl) (m N) (n N) (hn N)
      (Real.exp (x * H N)) (Real.exp_pos _) ξ
    refine ⟨fun N ↦ (ht N).1, fun ε hε ↦ ?_⟩
    filter_upwards [hb.1 ε hε, hb.2 ε hε]
      with N hlo hhi
    rw [(ht N).2, hrate]
    simp only [← hH' N] at hlo hhi
    exact ⟨hlo, hhi⟩
  | path o =>
    cases o with
    | inc =>
      obtain ⟨cf, hcf, hcf', h⟩ :=
        LagrangianIntermittency.wings_fixed_pathIncrement d hd cstar hcstar κ hκ
      refine ⟨cf, hcf, hcf', fun R ↦ ?_⟩
      obtain ⟨γR, CR, hR, hR', hCR, h⟩ := h R
      refine ⟨γR, CR, hR, hR', hCR, ?_⟩
      intro γ hγ hsmall p hp hp' P hP hrot ν n m hν hn hϱ hH π hπ
      have hγ' : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hγ, hsmall.trans hR'⟩
      let := slopeLaw_probability hd .inc hπ
      have hq := lagae_quarter hγ hγ'.2
      let M N := toModel hd hq hcstar.1 (hν N) hP
      let H N := height (ν N) γ cstar (m N) (n N)
      let x : ℝ := (d : ℝ) / (2 * (d + 2)) + (1 / (d + 2)) * p
      have hx : (WingObs.path .inc).slope d p = x := by
        dsimp [WingObs.slope, WingObs.isDiss, x]
        ring_nf
      have hrate := wing_rate_length (d := d) x (WingObs.path .inc) rfl
      have hH' (N : ℕ) : H N = IntermittentField.height (M N).nu γ cstar (m N) (n N) :=
        height_eq _ _ _ (by have := hn N; omega)
      have hM N := isShellModel_toModel hd hq hcstar.1 (hν N) hP
      have hRot N := isRotationInvariant_toModel hd hq hcstar.1 (hν N) hP hrot
      have hb := h γ hγ' hsmall p (show 2 ≤ p from hp) hp' M hM hRot
        (fun _ ↦ rfl) m n hn hϱ (hH.congr hH') π hπ
      dsimp only at hb ⊢
      rw [hx]
      change (∀ N, AEMeasurable (_ : Env d × Vec d → ℝ≥0∞) _) ∧ _
      have ht (N : ℕ) := wing_transfer hd hγ' hcstar.1 (hν N) hP
        (WingObs.path .inc) (m N) (n N) (hn N)
        (Real.exp (x * H N)) (Real.exp_pos _) π (by
          have hMeas := hb.1 N
          simp only [← hH' N] at hMeas
          exact hMeas)
      refine ⟨fun N ↦ (ht N).1, fun ε hε ↦ ?_⟩
      filter_upwards [hb.2.1 ε hε, hb.2.2 ε hε]
        with N hlo hhi
      rw [(ht N).2, hrate]
      simp only [← hH' N] at hlo hhi
      exact ⟨hlo, hhi⟩
    | max =>
      obtain ⟨cf, hcf, hcf', h⟩ :=
        LagrangianIntermittency.wings_fixed_pathMaxIncrement d hd cstar hcstar κ hκ
      refine ⟨cf, hcf, hcf', fun R ↦ ?_⟩
      obtain ⟨γR, CR, hR, hR', hCR, h⟩ := h R
      refine ⟨γR, CR, hR, hR', hCR, ?_⟩
      intro γ hγ hsmall p hp hp' P hP hrot ν n m hν hn hϱ hH π hπ
      have hγ' : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hγ, hsmall.trans hR'⟩
      let := slopeLaw_probability hd .max hπ
      have hq := lagae_quarter hγ hγ'.2
      let M N := toModel hd hq hcstar.1 (hν N) hP
      let H N := height (ν N) γ cstar (m N) (n N)
      let x : ℝ := (d : ℝ) / (2 * (d + 2)) + (1 / (d + 2)) * p
      have hx : (WingObs.path .max).slope d p = x := by
        dsimp [WingObs.slope, WingObs.isDiss, x]
        ring_nf
      have hrate := wing_rate_length (d := d) x (WingObs.path .max) rfl
      have hH' (N : ℕ) : H N = IntermittentField.height (M N).nu γ cstar (m N) (n N) :=
        height_eq _ _ _ (by have := hn N; omega)
      have hM N := isShellModel_toModel hd hq hcstar.1 (hν N) hP
      have hRot N := isRotationInvariant_toModel hd hq hcstar.1 (hν N) hP hrot
      have hb := h γ hγ' hsmall p (show 2 ≤ p from hp) hp' M hM hRot
        (fun _ ↦ rfl) m n hn hϱ (hH.congr hH') π hπ
      dsimp only at hb ⊢
      rw [hx]
      change (∀ N, AEMeasurable (_ : Env d × Vec d → ℝ≥0∞) _) ∧ _
      have ht (N : ℕ) := wing_transfer hd hγ' hcstar.1 (hν N) hP
        (WingObs.path .max) (m N) (n N) (hn N)
        (Real.exp (x * H N)) (Real.exp_pos _) π (by
          have hMeas := hb.1 N
          simp only [← hH' N] at hMeas
          exact hMeas)
      refine ⟨fun N ↦ (ht N).1, fun ε hε ↦ ?_⟩
      filter_upwards [hb.2.1 ε hε, hb.2.2 ε hε]
        with N hlo hhi
      rw [(ht N).2, hrate]
      simp only [← hH' N] at hlo hhi
      exact ⟨hlo, hhi⟩
    | diss =>
      obtain ⟨cf, hcf, hcf', h⟩ :=
        LagrangianIntermittency.wings_fixed_pathDissipation d hd cstar hcstar κ hκ
      refine ⟨cf, hcf, hcf', fun R ↦ ?_⟩
      obtain ⟨γR, CR, hR, hR', hCR, h⟩ := h R
      refine ⟨γR, CR, hR, hR', hCR, ?_⟩
      intro γ hγ hsmall p hp hp' P hP hrot ν n m hν hn hϱ hH π hπ
      have hγ' : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hγ, hsmall.trans hR'⟩
      let := slopeLaw_probability hd .diss hπ
      have hq := lagae_quarter hγ hγ'.2
      let M N := toModel hd hq hcstar.1 (hν N) hP
      let H N := height (ν N) γ cstar (m N) (n N)
      let x : ℝ := 2 * (1 / ((d : ℝ) + 2)) * (2 * p - 1)
      have hx : (WingObs.path .diss).slope d p = x := by
        dsimp [WingObs.slope, WingObs.isDiss, x]
        ring_nf
      have hrate := wing_rate_dissipation (d := d) x (WingObs.path .diss) rfl
      have hH' (N : ℕ) : H N = IntermittentField.height (M N).nu γ cstar (m N) (n N) :=
        height_eq _ _ _ (by have := hn N; omega)
      have hM N := isShellModel_toModel hd hq hcstar.1 (hν N) hP
      have hRot N := isRotationInvariant_toModel hd hq hcstar.1 (hν N) hP hrot
      have hb := h γ hγ' hsmall p (show 1 ≤ p from hp) hp' M hM hRot
        (fun _ ↦ rfl) m n hn hϱ (hH.congr hH') π hπ
      dsimp only at hb ⊢
      rw [hx]
      change (∀ N, AEMeasurable (_ : Env d × Vec d → ℝ≥0∞) _) ∧ _
      have ht (N : ℕ) := wing_transfer hd hγ' hcstar.1 (hν N) hP
        (WingObs.path .diss) (m N) (n N) (hn N)
        (Real.exp (x * H N)) (Real.exp_pos _) π (by
          have hMeas := hb.1 N
          simp only [← hH' N] at hMeas
          exact hMeas)
      refine ⟨fun N ↦ (ht N).1, fun ε hε ↦ ?_⟩
      filter_upwards [hb.2.1 ε hε, hb.2.2 ε hε]
        with N hlo hhi
      rw [(ht N).2, hrate]
      simp only [← hH' N] at hlo hhi
      exact ⟨hlo, hhi⟩


attribute [-instance] Homogenization.instMeasurableSpaceVec in
/-- Theorem 3.11(b), e.wings.joint. The joint limit for all five observables. -/
theorem lagae_wings_joint (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (o : WingObs) (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (hν : ∀ N, 0 < ν N) (P : ℕ → Measure (Env d))
    (hP : ∀ N, IsShellModel (P N) (γ N) cstar) (hrot : ∀ N, IsRotationInvariant (P N))
    (m n : ℕ → ℤ) (hn : ∀ N, n N + 2 ≤ m N)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R)
    (hH : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop atTop)
    (π : Measure (Vec d)) (hπ : o.IsSlopeLaw π) (x : ℝ) (hx : o.slope d o.start ≤ x) :
    let H : ℕ → ℝ := fun N ↦ height (ν N) (γ N) cstar (m N) (n N)
    let Z : ℕ → Env d × Vec d → ℝ≥0∞ := fun N ↦
      o.prob (P N) (ν N) (m N) (n N) (Real.exp (x * H N))
    (∀ N, AEMeasurable (Z N) ((P N).prod π)) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
      ENNReal.ofReal (Real.exp (H N * (-o.rate d x - ε))) ≤ (∫⁻ q, Z N q ∂(P N).prod π) ∧
        (∫⁻ q, Z N q ∂(P N).prod π) ≤ ENNReal.ofReal (Real.exp (H N * (-o.rate d x + ε))) := by
  cases o with
  | grad =>
    let M N := toModel hd (lagae_quarter (hγ N).1 (hγ N).2) hcstar.1 (hν N) (hP N)
    let H N := height (ν N) (γ N) cstar (m N) (n N)
    have hH' (N : ℕ) : H N = IntermittentField.height (M N).nu (γ N) cstar (m N) (n N) :=
      height_eq _ _ _ (by have := hn N; omega)
    have hM N := isShellModel_toModel hd (lagae_quarter (hγ N).1 (hγ N).2) hcstar.1 (hν N) (hP N)
    have hRot N := isRotationInvariant_toModel hd (lagae_quarter (hγ N).1 (hγ N).2) hcstar.1
      (hν N) (hP N) (hrot N)
    have hrate := wing_rate_length (d := d) x WingObs.grad rfl
    have hthreshold : (d : ℝ) / (2 * (d + 2)) + 2 * (1 / (d + 2)) ≤ x := by
      convert hx using 1
      dsimp [WingObs.slope, WingObs.isDiss, WingObs.start]
      ring_nf
    rcases hπ with ⟨ξ, hξ, rfl⟩
    have hb := LagrangianIntermittency.wings_joint_gradient d hd cstar hcstar R γ
      (fun N ↦ (hγ N).1) hγ0 M hM hRot m n hn hϱ (hH.congr hH') ξ (by rwa [lagae_vecNorm_eq]) x hthreshold
    dsimp only at hb ⊢
    have ht (N : ℕ) := wing_cell_transfer hd (hγ N) hcstar.1 (hν N) (hP N)
      WingObs.grad (Or.inl rfl) (m N) (n N) (hn N)
      (Real.exp (x * H N)) (Real.exp_pos _) ξ
    refine ⟨fun N ↦ (ht N).1, fun ε hε ↦ ?_⟩
    filter_upwards [hb.1 ε hε, hb.2 ε hε]
      with N hlo hhi
    rw [(ht N).2, hrate]
    simp only [← hH' N] at hlo hhi
    exact ⟨hlo, hhi⟩
  | cellDiss =>
    let M N := toModel hd (lagae_quarter (hγ N).1 (hγ N).2) hcstar.1 (hν N) (hP N)
    let H N := height (ν N) (γ N) cstar (m N) (n N)
    have hH' (N : ℕ) : H N = IntermittentField.height (M N).nu (γ N) cstar (m N) (n N) :=
      height_eq _ _ _ (by have := hn N; omega)
    have hM N := isShellModel_toModel hd (lagae_quarter (hγ N).1 (hγ N).2) hcstar.1 (hν N) (hP N)
    have hRot N := isRotationInvariant_toModel hd (lagae_quarter (hγ N).1 (hγ N).2) hcstar.1
      (hν N) (hP N) (hrot N)
    have hrate := wing_rate_dissipation (d := d) x WingObs.cellDiss rfl
    have hthreshold : 2 * (1 / ((d : ℝ) + 2)) ≤ x := by
      convert hx using 1
      dsimp [WingObs.slope, WingObs.isDiss, WingObs.start]
      ring_nf
    rcases hπ with ⟨ξ, hξ, rfl⟩
    have hb := LagrangianIntermittency.wings_joint_dissipation d hd cstar hcstar R γ
      (fun N ↦ (hγ N).1) hγ0 M hM hRot m n hn hϱ (hH.congr hH') ξ (by rwa [lagae_vecNorm_eq]) x hthreshold
    dsimp only at hb ⊢
    have ht (N : ℕ) := wing_cell_transfer hd (hγ N) hcstar.1 (hν N) (hP N)
      WingObs.cellDiss (Or.inr rfl) (m N) (n N) (hn N)
      (Real.exp (x * H N)) (Real.exp_pos _) ξ
    refine ⟨fun N ↦ (ht N).1, fun ε hε ↦ ?_⟩
    filter_upwards [hb.1 ε hε, hb.2 ε hε]
      with N hlo hhi
    rw [(ht N).2, hrate]
    simp only [← hH' N] at hlo hhi
    exact ⟨hlo, hhi⟩
  | path o =>
    cases o with
    | inc =>
      let M N := toModel hd (lagae_quarter (hγ N).1 (hγ N).2) hcstar.1 (hν N) (hP N)
      let H N := height (ν N) (γ N) cstar (m N) (n N)
      have hH' (N : ℕ) : H N = IntermittentField.height (M N).nu (γ N) cstar (m N) (n N) :=
        height_eq _ _ _ (by have := hn N; omega)
      have hM N := isShellModel_toModel hd (lagae_quarter (hγ N).1 (hγ N).2) hcstar.1 (hν N) (hP N)
      have hRot N := isRotationInvariant_toModel hd (lagae_quarter (hγ N).1 (hγ N).2) hcstar.1
        (hν N) (hP N) (hrot N)
      have hrate := wing_rate_length (d := d) x (WingObs.path .inc) rfl
      have hthreshold : (d : ℝ) / (2 * (d + 2)) + 2 * (1 / (d + 2)) ≤ x := by
        convert hx using 1
        dsimp [WingObs.slope, WingObs.isDiss, WingObs.start]
        ring_nf
      let := slopeLaw_probability hd .inc hπ
      have hb := LagrangianIntermittency.wings_joint_pathIncrement d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hn
        hϱ (hH.congr hH') π hπ x hthreshold
      dsimp only at hb ⊢
      have ht (N : ℕ) := wing_transfer hd (hγ N) hcstar.1 (hν N) (hP N)
        (WingObs.path .inc) (m N) (n N) (hn N)
        (Real.exp (x * H N)) (Real.exp_pos _) π (by
          have hMeas := hb.1 N
          simp only [← hH' N] at hMeas
          exact hMeas)
      refine ⟨fun N ↦ (ht N).1, fun ε hε ↦ ?_⟩
      filter_upwards [hb.2.1 ε hε, hb.2.2 ε hε]
        with N hlo hhi
      rw [(ht N).2, hrate]
      simp only [← hH' N] at hlo hhi
      exact ⟨hlo, hhi⟩
    | max =>
      let M N := toModel hd (lagae_quarter (hγ N).1 (hγ N).2) hcstar.1 (hν N) (hP N)
      let H N := height (ν N) (γ N) cstar (m N) (n N)
      have hH' (N : ℕ) : H N = IntermittentField.height (M N).nu (γ N) cstar (m N) (n N) :=
        height_eq _ _ _ (by have := hn N; omega)
      have hM N := isShellModel_toModel hd (lagae_quarter (hγ N).1 (hγ N).2) hcstar.1 (hν N) (hP N)
      have hRot N := isRotationInvariant_toModel hd (lagae_quarter (hγ N).1 (hγ N).2) hcstar.1
        (hν N) (hP N) (hrot N)
      have hrate := wing_rate_length (d := d) x (WingObs.path .max) rfl
      have hthreshold : (d : ℝ) / (2 * (d + 2)) + 2 * (1 / (d + 2)) ≤ x := by
        convert hx using 1
        dsimp [WingObs.slope, WingObs.isDiss, WingObs.start]
        ring_nf
      let := slopeLaw_probability hd .max hπ
      have hb := LagrangianIntermittency.wings_joint_pathMaxIncrement d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hn
        hϱ (hH.congr hH') π hπ x hthreshold
      dsimp only at hb ⊢
      have ht (N : ℕ) := wing_transfer hd (hγ N) hcstar.1 (hν N) (hP N)
        (WingObs.path .max) (m N) (n N) (hn N)
        (Real.exp (x * H N)) (Real.exp_pos _) π (by
          have hMeas := hb.1 N
          simp only [← hH' N] at hMeas
          exact hMeas)
      refine ⟨fun N ↦ (ht N).1, fun ε hε ↦ ?_⟩
      filter_upwards [hb.2.1 ε hε, hb.2.2 ε hε]
        with N hlo hhi
      rw [(ht N).2, hrate]
      simp only [← hH' N] at hlo hhi
      exact ⟨hlo, hhi⟩
    | diss =>
      let M N := toModel hd (lagae_quarter (hγ N).1 (hγ N).2) hcstar.1 (hν N) (hP N)
      let H N := height (ν N) (γ N) cstar (m N) (n N)
      have hH' (N : ℕ) : H N = IntermittentField.height (M N).nu (γ N) cstar (m N) (n N) :=
        height_eq _ _ _ (by have := hn N; omega)
      have hM N := isShellModel_toModel hd (lagae_quarter (hγ N).1 (hγ N).2) hcstar.1 (hν N) (hP N)
      have hRot N := isRotationInvariant_toModel hd (lagae_quarter (hγ N).1 (hγ N).2) hcstar.1
        (hν N) (hP N) (hrot N)
      have hrate := wing_rate_dissipation (d := d) x (WingObs.path .diss) rfl
      have hthreshold : 2 * (1 / ((d : ℝ) + 2)) ≤ x := by
        convert hx using 1
        dsimp [WingObs.slope, WingObs.isDiss, WingObs.start]
        ring_nf
      let := slopeLaw_probability hd .diss hπ
      have hb := LagrangianIntermittency.wings_joint_pathDissipation d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hn
        hϱ (hH.congr hH') π hπ x hthreshold
      dsimp only at hb ⊢
      have ht (N : ℕ) := wing_transfer hd (hγ N) hcstar.1 (hν N) (hP N)
        (WingObs.path .diss) (m N) (n N) (hn N)
        (Real.exp (x * H N)) (Real.exp_pos _) π (by
          have hMeas := hb.1 N
          simp only [← hH' N] at hMeas
          exact hMeas)
      refine ⟨fun N ↦ (ht N).1, fun ε hε ↦ ?_⟩
      filter_upwards [hb.2.1 ε hε, hb.2.2 ε hε]
        with N hlo hhi
      rw [(ht N).2, hrate]
      simp only [← hH' N] at hlo hhi
      exact ⟨hlo, hhi⟩

end
end IntermittencyChallenge
end
