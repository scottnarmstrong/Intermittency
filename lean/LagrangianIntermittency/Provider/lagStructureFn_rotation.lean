module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.haarO
public import AnomalousScaling.Frozen.Defs.latticePt
public import LagrangianIntermittency.Frozen.Defs.dissipation
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagStructureFnAvg
public import LagrangianIntermittency.Frozen.Defs.rotContinuousSolution
import LagrangianIntermittency.Paths.RotationBind.Sphere
import LagrangianIntermittency.Paths.RotationBind.Transfer
import LagrangianIntermittency.Paths.Measurable.Observables
import LagrangianIntermittency.Paths.Measurable.Indep
import LagrangianIntermittency.Similarity.Ratios.Measurable
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts

/-! Proof of `LagrangianIntermittency.lagStructureFn_rotation`.

Remark 2.6 (`01-statements.tex:98–100`; 07:80–82): sample by sample the observables of the rotated
problem are those of the rotated sample `ω^R = envPull R 0 ω` with slope `Rᵗe`; then `ω^R` has the
law of `ω`, and the Haar image of `R ↦ Rᵗe` is `σ`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency.Provider

open LagrangianIntermittency.Paths

noncomputable section

variable {d : ℕ}

/-- Remark 2.6 (`01-statements.tex:98–100`) as a lemma. For `R ∈ O(d)` and a unit slope `e`: (i) the
expected moments of the increment of `u^R ∈ ℓ_e + H¹₀(R□_m)` along the cutoff diffusion started
uniformly in `R□_{m−2}` and stopped at `τ_n ∧ T(R□_m)`, of its maximum and of the dissipation along
the path are `S^L_p(m,n;Rᵗe)`, `S^{L,*}_p(m,n;Rᵗe)`, `D^L_p(m,n;Rᵗe)`; (ii) their Haar averages are
the `σ`-averages; (iii) the dissipations of `u^R` in the rotated cells `R Q`, `Q ∈ 𝒞_n(□_{m−2})`,
have the joint law of the `D_Q[Rᵗe]`. -/
theorem lagStructureFn_rotation (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M) (m n : ℤ) (hmn : n + 2 ≤ m)
    (p : ℝ) (hp : 1 ≤ p) (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    haveI : NeZero d := ⟨by omega⟩
    let τ : ℝ≥0 := (diffusiveTime M n).toNNReal
    let L : (ℤ → ShellField d) → Vec d → PathLaw d := fun ω ↦
      cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω
    let gR : Matrix.orthogonalGroup (Fin d) ℝ → (ℤ → ShellField d) → Vec d → Vec d := fun R ω ↦
      solutionGrad (rotCube R.1 0 m) (rotCube_isDomain R.2 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (rotCube_isDomain R.2 0 m).2.1) e 0
    (∀ R : Matrix.orthogonalGroup (Fin d) ℝ,
      ∫⁻ ω, startAverage (L ω) (rotCube R.1 0 (m - 2)) (fun w ↦ ENNReal.ofReal
          (|pathIncrement (rotCube R.1 0 m) (rotContinuousSolution M R.2 m e ω) τ w| ^ p))
          ∂M.P.toMeasure = lagStructureFn M hd hγ p m n (matVecMul R.1.transpose e) ∧
      ∫⁻ ω, startAverage (L ω) (rotCube R.1 0 (m - 2)) (fun w ↦
          pathMaxIncrement (rotCube R.1 0 m) (rotContinuousSolution M R.2 m e ω) τ w ^ p)
          ∂M.P.toMeasure = lagMaxStructureFn M hd hγ p m n (matVecMul R.1.transpose e) ∧
      ∫⁻ ω, startAverage (L ω) (rotCube R.1 0 (m - 2)) (fun w ↦
          pathDissipation (rotCube R.1 0 m) M.nu (gR R ω) τ w ^ (p / 2))
          ∂M.P.toMeasure = lagDissipationFn M hd hγ p m n (matVecMul R.1.transpose e)) ∧
    ∫⁻ R, lagStructureFn M hd hγ p m n (matVecMul R.1.transpose e) ∂haarO d =
        lagStructureFnAvg M hd hγ p m n ∧
    ∫⁻ R, lagMaxStructureFn M hd hγ p m n (matVecMul R.1.transpose e) ∂haarO d =
        lagMaxStructureFnAvg M hd hγ p m n ∧
    ∫⁻ R, lagDissipationFn M hd hγ p m n (matVecMul R.1.transpose e) ∂haarO d =
        lagDissipationFnAvg M hd hγ p m n ∧
    ∀ R : Matrix.orthogonalGroup (Fin d) ℝ,
      IdentDistrib
        (fun ω (y : cellIndex d n (m - 2)) ↦
          volumeAverage (rotCube R.1 (latticePt n y) n) fun x ↦ M.nu * vecNormSq (gR R ω x))
        (fun ω (y : cellIndex d n (m - 2)) ↦
          dissipation M m (cube (latticePt n y) n) (matVecMul R.1.transpose e) ω)
        M.P.toMeasure M.P.toMeasure :=
  by
  intro τ L gR
  -- the identities hold for every real `p`; `hp` belongs to the statement
  have _ := hp
  have : NeZero d := ⟨by omega⟩
  have hc : 0 < cstar := hcstar.1
  have hrot : ∀ (R : Mat d) (k : ℤ), rotCube R 0 k = matVecMul R '' cube 0 k := fun _ _ ↦ rfl
  have hu : ∀ (R : Matrix.orthogonalGroup (Fin d) ℝ) ω,
      (fun x ↦ rotContinuousSolution M R.2 m e ω (matVecMul R.1 x)) =
        continuousSolution M m (matVecMul R.1.transpose e) (envPull R.1 0 ω) := fun R ω ↦
    funext (lirot_rotContinuousSolution_apply M R.2 m e ω)
  have hgrad : ∀ (R : Matrix.orthogonalGroup (Fin d) ℝ) ω,
      ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) m),
        gR R ω (matVecMul R.1 x) = matVecMul R.1 (solutionGrad (cube 0 m) (cube_isDomain 0 m)
          (coeffField M.nu m (envPull R.1 0 ω))
          (coeffField_isUniformlyElliptic M.nu_pos m _ (cube_isDomain 0 m).2.1)
          (matVecMul R.1.transpose e) 0 x) := fun R ω ↦
    lirot_solutionGrad_rotation R.2 m (rigidPull_coeffField R.2 0 M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (rotCube_isDomain R.2 0 m).2.1) _ e
  have hnorm : ∀ (R : Matrix.orthogonalGroup (Fin d) ℝ) (v : Vec d),
      vecNormSq (matVecMul R.1 v) = vecNormSq v := fun R v ↦
    vecDot_matVecMul_orthogonal R.2 v v
  have hlaw : ∀ (R : Matrix.orthogonalGroup (Fin d) ℝ) (Q : (ℤ → ShellField d) → ℝ≥0∞),
      Measurable Q → ∫⁻ ω, Q (envPull R.1 0 ω) ∂M.P.toMeasure = ∫⁻ ω, Q ω ∂M.P.toMeasure :=
    fun R Q hQ ↦ by
      rw [← lintegral_map hQ (measurable_envPull R.1 0), map_envPull M hRot R.2]
  have hξ : ∀ ξ : Vec d, Measurable fun ω : ℤ → ShellField d ↦ (ω, ξ) := fun ξ ↦
    measurable_id.prodMk measurable_const
  -- (stated without an expected type for `comp`, which would unfold the observables)
  have hm₁ : ∀ ξ : Vec d, Measurable (quenchedLagStructureFn M hd hγ p m n ξ) := fun ξ ↦ by
    have h := (measurable_quenchedLagStructureFn M hM hc hd hγ p m n).comp (hξ ξ)
    simpa only [Function.comp_def] using h
  have hm₂ : ∀ ξ : Vec d, Measurable (quenchedLagMaxStructureFn M hd hγ p m n ξ) := fun ξ ↦ by
    have h := (measurable_quenchedLagMaxStructureFn M hM hc hd hγ p m n).comp (hξ ξ)
    simpa only [Function.comp_def] using h
  have hm₃ : ∀ ξ : Vec d, Measurable (quenchedLagDissipationFn M hd hγ p m n ξ) := fun ξ ↦ by
    have h := (measurable_quenchedLagDissipationFn M hM hc hd hγ p m n).comp (hξ ξ)
    simpa only [Function.comp_def] using h
  refine ⟨fun R ↦ ⟨?_, ?_, ?_⟩,
    lirot_lintegral_haarO_sphere (by omega) he (measurable_lagStructureFn M hM hc hd hγ p m n),
    lirot_lintegral_haarO_sphere (by omega) he (measurable_lagMaxStructureFn M hM hc hd hγ p m n),
    lirot_lintegral_haarO_sphere (by omega) he (measurable_lagDissipationFn M hM hc hd hγ p m n),
    fun R ↦ ?_⟩
  · refine Eq.trans (lintegral_congr fun ω ↦ ?_) (hlaw R _ (hm₁ (matVecMul R.1.transpose e)))
    rw [hrot, hrot, lirot_startAverage_rotation hd hγ _ m R.2]
    simp only [lirot_pathIncrement_rotPath R.2, hu]
    rfl
  · refine Eq.trans (lintegral_congr fun ω ↦ ?_) (hlaw R _ (hm₂ (matVecMul R.1.transpose e)))
    rw [hrot, hrot, lirot_startAverage_rotation hd hγ _ m R.2]
    simp only [lirot_pathMaxIncrement_rotPath R.2, hu]
    rfl
  · refine Eq.trans (lintegral_congr fun ω ↦ ?_) (hlaw R _ (hm₃ (matVecMul R.1.transpose e)))
    rw [hrot, hrot, lirot_startAverage_rotation hd hγ _ m R.2]
    simp only [lirot_pathDissipation_rotPath R.2]
    refine (startAverage_pathDissipation_congr hd hγ _ m _ (cube_isDomain (0 : Vec d) m).1
      (cube_sub_two_subset 0 m) M.nu (hgrad R ω) _ _).trans ?_
    simp only [pathDissipation, hnorm]
    rfl
  · have hcell : ∀ y : cellIndex d n (m - 2), cube (latticePt n (y : Fin d → ℤ)) n ⊆ cube 0 m :=
      fun y ↦ by
        have h := (cube_cellPartition (show n ≤ m - 2 by omega) (0 : Vec d)).2.1 y.1 y.2
        exact (show cube (latticePt n (y : Fin d → ℤ)) n ⊆ cube 0 (m - 2) by
          simpa [latticePt] using h).trans (cube_sub_two_subset 0 m)
    set F : (ℤ → ShellField d) → cellIndex d n (m - 2) → ℝ := fun ω y ↦
      dissipation M m (cube (latticePt n y) n) (matVecMul R.1.transpose e) ω with hF_def
    have hF : Measurable F := Measurable.of_eval fun y ↦
      liratio_measurable_dissipation M m n _ _ (hcell y)
    have h : (fun ω (y : cellIndex d n (m - 2)) ↦
        volumeAverage (rotCube R.1 (latticePt n y) n) fun x ↦ M.nu * vecNormSq (gR R ω x)) =
        F ∘ envPull R.1 0 := by
      funext ω y
      have hQ : rotCube R.1 (latticePt n (y : Fin d → ℤ)) n =
          matVecMul R.1 '' cube (latticePt n (y : Fin d → ℤ)) n := rfl
      simp only [Function.comp_apply, hF_def, dissipation, volumeAverage, hQ,
        lirot_volume_image R.2, lirot_setIntegral_image R.2]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (hcell y) (hgrad R ω)] with x hx
      rw [hx, hnorm]
    rw [h]
    refine ⟨(hF.comp (measurable_envPull R.1 0)).aemeasurable, hF.aemeasurable, ?_⟩
    rw [← Measure.map_map hF (measurable_envPull R.1 0), map_envPull M hRot R.2]

end

end LagrangianIntermittency.Provider
