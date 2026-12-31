module
public import QuenchedIntermittencyChallenges.«LAG-L».Vocabulary
public import QuenchedIntermittencyChallenges.Bridge.Cells
public import QuenchedIntermittencyChallenges.Bridge.Lag
public import QuenchedIntermittencyChallenges.Bridge.AS
import LagrangianIntermittency.Frozen.tendsto_law_path
import LagrangianIntermittency.Frozen.tendsto_law_mixture
import LagrangianIntermittency.Frozen.tendsto_lagMoments
import LagrangianIntermittency.Frozen.tendsto_lagStructureFn_normalized
import LagrangianIntermittency.Frozen.tendsto_refined_similarity_law
import LagrangianIntermittency.Frozen.tendsto_increments_tree
import LagrangianIntermittency.Frozen.existsUnique_isContinuousRep_cube
import LagrangianIntermittency.Frozen.continuousSolution_eq
import LagrangianIntermittency.PathLaw.Triple.Start
import LagrangianIntermittency.Laws.Joint.Window
import LagrangianIntermittency.Process.Duality.Occupation
import LagrangianIntermittency.Paths.Measurable.Solution
import IntermittentField.Variance.Main.Large
import IntermittentField.Genealogy.Descent.Point
import AnomalousScaling.Prelim.HomogDet.Transport
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
import MatrixChaos.Frozen.exists_isSlBrownian
import MatrixChaos.Frozen.exists_isEdgeFamily
import MatrixChaos.Frozen.exists_rootedMetricTree_of_isTreeData
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

public import MatrixChaos.Frozen.Defs.brownianSL
public import LagrangianIntermittency.Frozen.Defs.gaussAbsMoment
public import LagrangianIntermittency.Frozen.Defs.windowOf
public import IntermittentField.Frozen.Defs.cellOf
public import LagrangianIntermittency.Frozen.Defs.lagStructureFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagFlatness

/-! # Transport lemmas for LAG-L -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise BoundedContinuousFunction Classical

namespace IntermittencyChallenge
noncomputable section
open Bridge
variable {d : ℕ}

theorem lagl_isH10_of_ae_value {U : Set (Vec d)} {u v : Vec d → ℝ} {D : Vec d → Vec d}
    (huv : u =ᵐ[volume.restrict U] v) (hu : IsH10 U u D) : IsH10 U v D := by
  obtain ⟨hu, hD, φ, hφ, hlim, hgrad⟩ := hu
  exact ⟨hu.ae_eq huv, hD, φ, hφ, hlim.congr fun n ↦ eLpNorm_congr_ae
    (huv.mono fun x hx ↦ congrArg (φ n x - ·) hx), hgrad⟩

open MarkovProcess in
theorem lagl_isRealWiener_iff (W : Measure C(ℝ≥0, ℝ)) :
    IsRealWiener W ↔ W = MarkovProcess.brownianMotion 0 := by
  let μ : Measure C(ℝ≥0, ℝ) := MarkovProcess.brownianMotion 0
  have h := MarkovProcess.isBrownianReal_brownianMotion 0
  have hB : IsPreBrownianReal (fun (t : ℝ≥0) (p : C(ℝ≥0, ℝ)) ↦ p t) μ :=
    ProbabilityTheory.HasIndepIncrements.isPreBrownianReal_of_hasLaw
      (by simpa only [sub_zero] using h.hasLaw_eval)
      (by
        intro n t ht
        simpa only [sub_zero] using h.hasIndepIncrements n t ht)
  have hc : IsRealWiener μ := ⟨inferInstance, hB, ae_of_all _ fun w ↦ w.continuous⟩
  refine ⟨fun hW ↦ ?_, fun hEq ↦ hEq ▸ hc⟩
  let evalPath (w : C(ℝ≥0, ℝ)) : ℝ≥0 → ℝ := w
  have hmeas : Measurable evalPath := .of_eval ContinuousMap.measurable_eval
  have hle : borel C(ℝ≥0, ℝ) ≤ MeasurableSpace.comap evalPath inferInstance := by
    rw [ContinuousMap.borel_eq_iSup_comap_eval]
    exact iSup_le fun t ↦ by
      rw [← BorelSpace.measurable_eq (α := ℝ)]
      let : MeasurableSpace C(ℝ≥0, ℝ) := MeasurableSpace.comap evalPath inferInstance
      exact ((measurable_pi_apply t).comp (comap_measurable evalPath)).comap_le
  have heq : W.map evalPath = μ.map evalPath := by
    refine IsProjectiveLimit.unique (P := ProbabilityTheory.BrownianReal.projectiveFamily) ?_ ?_
    · intro I
      rw [Measure.map_map (Finset.measurable_restrict I) hmeas]
      exact ((hW.2).hasLaw I).map_eq
    · intro I
      rw [Measure.map_map (Finset.measurable_restrict I) hmeas]
      exact (hB.hasLaw I).map_eq
  ext s hs
  obtain ⟨S, hS, rfl⟩ := hle s hs
  simpa only [Measure.map_apply hmeas hS] using
    congrArg (fun m : Measure (ℝ≥0 → ℝ) ↦ m S) heq

theorem MatrixChaos.IsSlBrownian.toOriginal {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
    (h : MatrixChaos.IsSlBrownian P G σS2 σΩ2) : _root_.MatrixChaos.IsSlBrownian P G σS2 σΩ2 where
  measurable := h.measurable
  continuous := h.continuous
  zero := h.zero
  traceless := h.traceless
  gaussian := h.gaussian
  indepIncrements := h.indepIncrements
  cov := h.cov


def MatrixChaos.RootedMetricTree.toOriginal {m : ℕ} (T : MatrixChaos.RootedMetricTree m) :
    _root_.MatrixChaos.RootedMetricTree m where
  V := T.V
  finite := T.finite
  G := T.G
  isTree := T.isTree
  root := T.root
  len := T.len
  len_nonneg := T.len_nonneg
  mark := T.mark
theorem MatrixChaos.IsEdgeFamily.toOriginal {d m : ℕ} {T : MatrixChaos.RootedMetricTree m}
    {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} {P₀ : Measure Ω₀}
    {Ξ : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ}
    {Y : ℝ≥0 → Ω₀ →ₘ[P₀] Matrix (Fin d) (Fin d) ℝ}
    (h : MatrixChaos.IsEdgeFamily T P Ξ P₀ Y) :
    _root_.MatrixChaos.IsEdgeFamily T.toOriginal P Ξ P₀ Y where
  indep := h.indep
  law := h.law

namespace MatrixChaos

/-- The matrix Brownian limit exists and is unique modulo null sets. -/
theorem lagl_existsUnique_tendstoInL2_eulerProductRight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Mat d} {σS2 σΩ2 : ℝ}
    (hG : IsSlBrownian P G σS2 σΩ2) (T : ℝ≥0) :
    ∃! L : Ω →ₘ[P] Mat d, TendstoInL2 P (fun n : ℕ ↦ eulerProductRight G T (2 ^ n)) atTop L := by
  exact _root_.MatrixChaos.existsUnique_tendstoInL2_eulerProductRight hG.toOriginal T

end MatrixChaos

theorem lagl_brownianSL_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Mat d} (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2))
    (t : ℝ≥0) : MatrixChaos.brownianSL (P := P) G t = _root_.MatrixChaos.brownianSL hG.toOriginal t := by
  obtain ⟨L, hL, hu⟩ := MatrixChaos.lagl_existsUnique_tendstoInL2_eulerProductRight hG t
  have hchosen : MatrixChaos.TendstoInL2 P (fun n : ℕ ↦
      MatrixChaos.eulerProductRight G t (2 ^ n)) atTop (MatrixChaos.brownianSL (P := P) G t) :=
    Classical.epsilon_spec (p := fun L : Ω →ₘ[P] Mat d ↦
      MatrixChaos.TendstoInL2 P (fun n : ℕ ↦ MatrixChaos.eulerProductRight G t (2 ^ n)) atTop L) ⟨L, hL⟩
  exact (hu _ hchosen).trans
    (hu _ (Classical.choose_spec
      (_root_.MatrixChaos.existsUnique_tendstoInL2_eulerProductRight hG.toOriginal t).exists)).symm

theorem lagl_vnorm_eq (x : Vec d) : vnorm x = Homogenization.Book.Ch02.vecNorm x := rfl

theorem lagl_vnorm_sq (x : Vec d) : vnorm x ^ 2 = Homogenization.vecNormSq x :=
  Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq x

theorem lagl_gaussAbsMoment_eq (p : ℝ) :
    gaussAbsMoment p = LagrangianIntermittency.gaussAbsMoment p := by
  unfold gaussAbsMoment LagrangianIntermittency.gaussAbsMoment
  rfl

theorem lagl_growthExponent_eq (d : ℕ) (p : ℝ) :
    growthExponent d p = AnomalousScaling.growthExponent d p := by
  unfold growthExponent AnomalousScaling.growthExponent
  rfl

theorem lagl_windowOf_eq {E : Type*} [TopologicalSpace E] [Zero E]
    (a b τ : ℝ) (f : ℝ≥0 → E) :
    windowOf a b τ f = LagrangianIntermittency.windowOf a b τ f := rfl

theorem lagl_matVecMul_eq (A : Mat d) (x : Vec d) :
    Homogenization.matVecMul A x = A *ᵥ x := rfl

theorem lagl_cellOf_eq (n : ℤ) (x : Vec d) : cellOf n x = IntermittentField.cellOf n x := rfl

theorem lagl_latticePt_eq (n : ℤ) (z : Fin d → ℤ) :
    latticePt n z = AnomalousScaling.latticePt n z := by
  unfold latticePt AnomalousScaling.latticePt
  rfl

theorem lagl_cells_eq (n k : ℤ) : cells d n k = AnomalousScaling.cellIndex d n k := by
  ext i
  change latticePt n i ∈ cube 0 k ↔ _ 
  rw [cube_eq, AnomalousScaling.cube_zero_eq, lagl_latticePt_eq]
  rfl

theorem lagl_gamma {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) : 0 < γ ∧ γ ≤ 1 / 4 :=
  ⟨hγ.1, hγ.2.trans (by norm_num)⟩

section
variable (hd : 2 ≤ d) {P : Measure (Env d)} {ν γ cstar : ℝ}
  (hγ : 0 < γ ∧ γ ≤ 1 / 32) (hc : 0 < cstar) (hν : 0 < ν) (hP : IsShellModel P γ cstar)

abbrev lagl_libModel := toModel hd (lagl_gamma hγ) hc hν hP

include hd hγ hc hν hP

theorem lagl_time_eq (n : ℤ) :
    (diffusiveTime P ν n : ℝ) = LagrangianIntermittency.diffusiveTime (lagl_libModel hd hγ hc hν hP) n := by
  rw [diffusiveTime, effectiveDiffusivity_eq hd (lagl_gamma hγ) hc hν hP, Real.coe_toNNReal]
  · rfl
  · exact div_nonneg (zpow_nonneg (by norm_num) _) (Algsuperdiff.Section3.Annealed.sigmaBar _ _).2.le

theorem lagl_lagExpect_congr {m : ℤ} {F : Env d → Path d → ℝ≥0∞}
    {G : (ℤ → Algsuperdiff.Frozen.Assumptions.ShellField d) → Path d → ℝ≥0∞}
    (h : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume.restrict (cube 0 (m - 2)),
      ∀ᵐ w ∂diffusion ν m ω x, F ω w = G (envEquiv ω) w) :
    lagExpect P ν m F = LagrangianIntermittency.lagExpect (lagl_libModel hd hγ hc hν hP) hd hγ m G := by
  rw [← lagExpect_eq hd (lagl_gamma hγ) hc hν hP hγ]
  unfold lagExpect startAverage
  refine lintegral_congr_ae (h.mono fun ω hω ↦ ?_)
  exact congrArg ((volume (cube 0 (m - 2)))⁻¹ * ·)
    (lintegral_congr_ae (hω.mono fun _ hx ↦ lintegral_congr_ae hx))

theorem lagl_ae_diffusion_spec (m : ℤ) :
    ∀ᵐ ω ∂P, IsDiffusion (coeffField ν m ω) (diffusion ν m ω) ∧
      diffusion ν m ω = fun x ↦
        (LagrangianIntermittency.cutoffDiffusion hd hγ ⟨ν, hν⟩ m (envEquiv ω) x).toMeasure := by
  filter_upwards [ae_isDiffusion_iff hd (lagl_gamma hγ) hc hν hP hγ m] with ω hω
  have h := Classical.epsilon_spec ⟨_, (hω _).mpr rfl⟩
  exact ⟨h, (hω _).mp h⟩

theorem lagl_lag_avg_eq (o : PathObs) (p : ℝ) (m n : ℤ) :
    lagAvg o P ν p m n =
      match o with
      | .inc => LagrangianIntermittency.lagStructureFnAvg (lagl_libModel hd hγ hc hν hP) hd hγ p m n
      | .max => LagrangianIntermittency.lagMaxStructureFnAvg (lagl_libModel hd hγ hc hν hP) hd hγ p m n
      | .diss => LagrangianIntermittency.lagDissipationFnAvg (lagl_libModel hd hγ hc hν hP) hd hγ p m n := by
  cases o
  · exact lintegral_congr fun ξ ↦ lag_inc_eq hd (lagl_gamma hγ) hc hν hP hγ p m n ξ.1.ofLp
  · exact lintegral_congr fun ξ ↦ lag_max_eq hd (lagl_gamma hγ) hc hν hP hγ p m n ξ.1.ofLp
  · exact lintegral_congr fun ξ ↦ lag_diss_eq hd (lagl_gamma hγ) hc hν hP hγ p m n ξ.1.ofLp

theorem lagl_flatness_eq (p : ℝ) (m n : ℤ) :
    lagLawFlatness P ν p m n =
      LagrangianIntermittency.lagFlatness (lagl_libModel hd hγ hc hν hP) hd hγ p m n := by
  unfold lagLawFlatness LagrangianIntermittency.lagFlatness
  rw [lagl_lag_avg_eq hd hγ hc hν hP, lagl_lag_avg_eq hd hγ hc hν hP]

end

section
variable (hd : 2 ≤ d) {P : Measure (Env d)} {ν γ cstar : ℝ}
  (hγ : 0 < γ ∧ γ ≤ 1 / 32) (hc : 0 < cstar) (hν : 0 < ν) (hP : IsShellModel P γ cstar)
include hd hγ hc hν hP

/-- Occupation absolute continuity transfers the gradient representative simultaneously at all times. -/
theorem lagl_ae_pathDissipation (m : ℤ) (ξ : Vec d) :
    letI : NeZero d := ⟨by omega⟩
    ∀ᵐ ω ∂P, ∀ᵐ x ∂volume.restrict (cube 0 (m - 2)),
      ∀ᵐ w ∂diffusion ν m ω x, ∀ t : ℝ≥0,
        pathDissipation (cube 0 m) ν (solution (cube 0 m) (coeffField ν m ω) ξ).2 t w =
          LagrangianIntermittency.pathDissipation (AnomalousScaling.cube 0 m) ν
            (AnomalousScaling.solutionGrad (AnomalousScaling.cube 0 m)
              (AnomalousScaling.cube_isDomain 0 m) (AnomalousScaling.coeffField ν m (envEquiv ω))
              (AnomalousScaling.coeffField_isUniformlyElliptic hν m (envEquiv ω)
                (AnomalousScaling.cube_isDomain 0 m).2.1) ξ 0) t w := by
  let : NeZero d := ⟨by omega⟩
  filter_upwards [lagl_ae_diffusion_spec hd hγ hc hν hP m,
    ae_coeffField hd (lagl_gamma hγ) hc hP,
    ae_mem_omegaReg hd (lagl_gamma hγ) hc hν hP hγ.2] with ω hL hcoeff hreg
  rw [hL.2, cube_eq, cube_eq, ← funext (hcoeff ν m)]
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
  have hocc := LagrangianIntermittency.Process.ljdual_null hd hγ (lagl_libModel hd hγ hc hν hP)
    m hreg 0 (show (0 : ℝ) < 3 ^ m by positivity) φ hφ (hcube ▸ hφ0) 0
  rw [← hcube] at hocc
  have hinner : AnomalousScaling.cube (0 : Vec d) (m - 2) ⊆ Q := by
    change AnomalousScaling.cube (0 : Vec d) (m - 2) ⊆ AnomalousScaling.cube 0 m
    rw [← cube_eq, ← cube_eq]
    intro x hx i
    exact (hx i).trans_le (div_le_div_of_nonneg_right
      (zpow_le_zpow_right₀ (by norm_num) (show m - 2 ≤ m by omega)) (by norm_num))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hinner hocc] with x hx
  filter_upwards [hx] with w hw t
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

section
variable (hd : 2 ≤ d) {P : Measure (Env d)} {ν γ cstar : ℝ}
  (hγ : 0 < γ ∧ γ ≤ 1 / 32) (hc : 0 < cstar) (hν : 0 < ν) (hP : IsShellModel P γ cstar)
include hd hγ hc hν hP

theorem lagl_ae_cell_data [NeZero d] {m n : ℤ} (hnm : n ≤ m - 2) :
    ∀ᵐ ω ∂P, ∀ z ∈ AnomalousScaling.cellIndex d n (m - 2),
      cellMatrix ν m (cube (latticePt n z) n) ω =
        IntermittentField.cubeMatrix hν m 0 (AnomalousScaling.cube (AnomalousScaling.latticePt n z) n)
          (envEquiv ω) ∧
      energyTensor P ν m (cube (latticePt n z) n) ω =
        IntermittentField.energyTensor (lagl_libModel hd hγ hc hν hP) m
          (AnomalousScaling.cube (AnomalousScaling.latticePt n z) n) (envEquiv ω) := by
  filter_upwards [ae_cellMatrix hd (lagl_gamma hγ) hc hν hP,
    ae_energyTensor hd (lagl_gamma hγ) hc hν hP] with ω hB hY z hz
  have hsub := (IntermittentField.crvar2_cell_subset_zero (show n + 2 ≤ m by omega) hz).2
  have hsub' : cube (latticePt n z) n ⊆ cube (0 : Vec d) m := by
    simpa only [cube_eq, lagl_latticePt_eq] using hsub
  have hQ : cube (latticePt n z) n = AnomalousScaling.cube (AnomalousScaling.latticePt n z) n := by
    rw [cube_eq, lagl_latticePt_eq]
  exact ⟨(hB _ _ hsub').trans (congrArg (fun Q ↦ IntermittentField.cubeMatrix hν m 0 Q (envEquiv ω)) hQ),
    (hY _ _ hsub').trans (congrArg (fun Q ↦ IntermittentField.energyTensor (lagl_libModel hd hγ hc hν hP) m Q (envEquiv ω)) hQ)⟩

end

def lagl_doubleClock (w : Path d) : Path d :=
  ⟨fun t ↦ w (2 * t), w.continuous.comp (continuous_const.mul continuous_id)⟩

theorem lagl_doubleClock_apply (w : Path d) (t : ℝ≥0) : lagl_doubleClock w t = w (2 * t) := rfl

theorem lagl_measurable_doubleClock : Measurable (lagl_doubleClock (d := d)) :=
  ContinuousMap.measurable_iff_eval.2 fun t ↦ ContinuousMap.measurable_eval (2 * t)

theorem lagl_map_doubleClock {W : Measure (Path d)} (hW : IsWiener W) :
    W.map lagl_doubleClock =
      (SpontaneousStochasticity.Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure := by
  rw [(isWiener_iff W).mp hW]
  let μ := Measure.pi fun _ : Fin d ↦ MarkovProcess.brownianMotion 0
  let half : Set.Ioi (0 : ℝ) := ⟨1 / 2, by norm_num⟩
  let full : Set.Ioi (0 : ℝ) := ⟨1, one_pos⟩
  let F := SpontaneousStochasticity.Brown.brownianCoordinatePath (d := d)
  change (μ.map (F half)).map lagl_doubleClock = μ.map (F full)
  rw [Measure.map_map lagl_measurable_doubleClock
    (SpontaneousStochasticity.Brown.brownianCoordinatePath_continuous half).measurable]
  congr 1
  funext p
  ext t i
  have hhalf : SpontaneousStochasticity.Brown.brownianVarianceRate half = 1 := by
    apply NNReal.eq
    change 2 * (1 / 2 : ℝ) = 1
    norm_num
  have hfull : SpontaneousStochasticity.Brown.brownianVarianceRate full = 2 := by
    apply NNReal.eq
    change 2 * (1 : ℝ) = 2
    norm_num
  change p i (SpontaneousStochasticity.Brown.brownianVarianceRate half * (2 * t)) =
    p i (SpontaneousStochasticity.Brown.brownianVarianceRate full * t)
  rw [hhalf, hfull, one_mul]

theorem lagl_measurable_limit_window {E : Type*} [TopologicalSpace E] [PseudoMetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [Zero E]
    (a b : ℝ) (g : Vec d → E) (hg : Continuous g) :
    Measurable (fun w : Path d ↦ LagrangianIntermittency.windowOf a b 1 (fun t ↦ g (w t))) := by
  apply LagrangianIntermittency.Laws.lljoint_measurable_windowOf
  · intro t
    exact hg.measurable.comp (ContinuousMap.measurable_eval t)
  · intro w
    exact hg.comp (w.continuous.comp (continuous_real_toNNReal.comp
      (continuous_subtype_val.mul continuous_const)))

end
end IntermittencyChallenge
end
