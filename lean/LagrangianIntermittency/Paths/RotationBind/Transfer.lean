module

public import LagrangianIntermittency.Paths.Rotation.Law.Map
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.rotContinuousSolution
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.startAverage
public import LagrangianIntermittency.Frozen.Defs.pathMaxIncrement
public import LagrangianIntermittency.Frozen.Defs.pathDissipation
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Prelim.Pullback.Environment
import LagrangianIntermittency.Paths.Rotation.Law.Law
import LagrangianIntermittency.Continuity.Rep.Rotate
import LagrangianIntermittency.Frozen.continuousSolution_eq
import LagrangianIntermittency.Frozen.rotContinuousSolution_eq
import LagrangianIntermittency.Frozen.existsUnique_isContinuousRep_cube
import AnomalousScaling.Prelim.Pullback.Solution

/-!
# Rigid transfer of the path observables, sample by sample (*Lagrangian intermittency*, Remark 2.6, 07:80–82)

With `ω^R = envPull R 0 ω`: `u^R(Rx) = u(x)` for the solution `u` of `ω^R` with slope `Rᵗe`,
`∇u^R(Rx) = R∇u(x)` a.e., and the start average over `RS` of a path functional under `𝖯_ω` is the
start average over `S` of the rotated functional under `𝖯_{ω^R}`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess SpontaneousStochasticity
  AnomalousScaling Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
  DivergenceFormProcess.Form
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Paths

variable {d : ℕ} {R : Mat d}

/-- `x ↦ Rx` as a measurable equivalence. -/
private def lirot_rotEquiv (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) : Vec d ≃ᵐ Vec d where
  toFun := matVecMul R
  invFun := matVecMul (matTranspose R)
  left_inv := matVecMul_transpose_matVecMul hR
  right_inv := matVecMul_matVecMul_transpose hR
  measurable_toFun :=
    ((Matrix.mulVecLin R).continuous_of_finiteDimensional).measurable
  measurable_invFun :=
    ((Matrix.mulVecLin (matTranspose R)).continuous_of_finiteDimensional).measurable

/-- `w ↦ R ∘ w` as a measurable equivalence of path space; its inverse is `rotPath R`. -/
@[expose] def lirot_pathEquiv (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    ContinuousPath (Vec d) ≃ᵐ ContinuousPath (Vec d) where
  toFun := rotPath (matTranspose R)
  invFun := rotPath R
  left_inv w := ContinuousMap.ext fun t ↦ matVecMul_transpose_matVecMul hR (w t)
  right_inv w := ContinuousMap.ext fun t ↦ matVecMul_matVecMul_transpose hR (w t)
  measurable_toFun := measurable_rotPath _
  measurable_invFun := measurable_rotPath _

/-- The change of variables `x = Rx'` between `S` and `RS`. -/
theorem lirot_measurePreserving (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (S : Set (Vec d)) :
    MeasurePreserving (matVecMul R) (volume.restrict S) (volume.restrict (matVecMul R '' S)) :=
  (measurePreserving_matVecMul_orthogonal hR).restrict_image_emb
    (lirot_rotEquiv hR).measurableEmbedding S

/-- `|RS| = |S|`. -/
theorem lirot_volume_image (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (S : Set (Vec d)) :
    volume (matVecMul R '' S) = volume S := by
  have h := (lirot_measurePreserving hR S).measure_preimage_emb
    (lirot_rotEquiv hR).measurableEmbedding Set.univ
  simpa only [Set.preimage_univ, Measure.restrict_apply_univ] using h.symm

/-- `∫_{RS} f = ∫_S f(R·)`. -/
theorem lirot_setIntegral_image (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (S : Set (Vec d))
    (f : Vec d → ℝ) : ∫ x in matVecMul R '' S, f x = ∫ x in S, f (matVecMul R x) :=
  ((lirot_measurePreserving hR S).integral_comp (lirot_rotEquiv hR).measurableEmbedding f).symm

/-- The start average over `RS` under `𝖯_ω` is the one over `S` under `𝖯_{ω^R}` of the rotated
functional. -/
theorem lirot_startAverage_rotation (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (ω : ℤ → ShellField d) (S : Set (Vec d)) (G : ContinuousPath (Vec d) → ℝ≥0∞) :
    startAverage (cutoffDiffusion hd hγ ν m ω) (matVecMul R '' S) G =
      startAverage (cutoffDiffusion hd hγ ν m (envPull R 0 ω)) S
        fun w ↦ G (rotPath (matTranspose R) w) := by
  unfold startAverage
  rw [lirot_volume_image hR, ← (lirot_measurePreserving hR S).lintegral_comp_emb
    (lirot_rotEquiv hR).measurableEmbedding]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  have hlaw : cutoffDiffusion hd hγ ν m ω (matVecMul R x) =
      (cutoffDiffusion hd hγ ν m (envPull R 0 ω) x).map (rotPath (matTranspose R)) := by
    have h := cutoffDiffusion_rotation hd hγ ν m (orthogonal_transpose_mem hR) (envPull R 0 ω) x
    rw [lirotB2_envPull_zero_envPull_zero hR] at h
    exact h.symm
  rw [hlaw, ProbabilityMeasure.toMeasure_map]
  exact lintegral_map_equiv G (lirot_pathEquiv hR)

/-- Exit times: `T(RU)` along `R ∘ w` is `T(U)` along `w`. -/
theorem lirot_exitTime_rotPath (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (U : Set (Vec d)) (w : ContinuousPath (Vec d)) :
    ContinuousPath.exitTime (matVecMul R '' U) (rotPath (matTranspose R) w) =
      ContinuousPath.exitTime U w := by
  have h : ∀ s, rotPath (matTranspose R) w s ∈ matVecMul R '' U ↔ w s ∈ U := fun s ↦
    (lirot_rotEquiv hR).injective.mem_set_image
  simp only [ContinuousPath.exitTime, h]

/-- `T(RU) ∧ t` along `R ∘ w` is `T(U) ∧ t` along `w`. -/
theorem lirot_stoppedTime_rotPath (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (U : Set (Vec d)) (t : ℝ≥0) (w : ContinuousPath (Vec d)) :
    stoppedTime (matVecMul R '' U) t (rotPath (matTranspose R) w) = stoppedTime U t w := by
  simp only [stoppedTime, lirot_exitTime_rotPath hR]

theorem lirot_pathIncrement_rotPath (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (U : Set (Vec d)) (u : Vec d → ℝ) (t : ℝ≥0) (w : ContinuousPath (Vec d)) :
    pathIncrement (matVecMul R '' U) u t (rotPath (matTranspose R) w) =
      pathIncrement U (fun x ↦ u (matVecMul R x)) t w := by
  unfold pathIncrement
  rw [lirot_stoppedTime_rotPath hR]
  rfl

theorem lirot_pathMaxIncrement_rotPath (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (U : Set (Vec d)) (u : Vec d → ℝ) (t : ℝ≥0) (w : ContinuousPath (Vec d)) :
    pathMaxIncrement (matVecMul R '' U) u t (rotPath (matTranspose R) w) =
      pathMaxIncrement U (fun x ↦ u (matVecMul R x)) t w := by
  simp only [pathMaxIncrement, lirot_pathIncrement_rotPath hR]

theorem lirot_pathDissipation_rotPath (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (U : Set (Vec d)) (ν : ℝ) (g : Vec d → Vec d) (t : ℝ≥0) (w : ContinuousPath (Vec d)) :
    pathDissipation (matVecMul R '' U) ν g t (rotPath (matTranspose R) w) =
      pathDissipation U ν (fun x ↦ g (matVecMul R x)) t w := by
  unfold pathDissipation
  rw [lirot_stoppedTime_rotPath hR]
  rfl

private theorem lirot_isContinuousRep_congr [NeZero d] {U : Set (Vec d)}
    {hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty} {a b : CoeffField d} (h : a = b)
    {ha : IsUniformlyElliptic U a} {hb : IsUniformlyElliptic U b} {ξ : Vec d} {u : Vec d → ℝ}
    (hu : IsContinuousRep U hU a ha ξ u) : IsContinuousRep U hU b hb ξ u := by
  subst h
  exact hu

/-- `u^R(Rx) = u(x)`: the continuous representative on `R□_m` is the rotated representative of the
rotated sample. -/
theorem lirot_rotContinuousSolution_apply (M : ABKModel d)
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (m : ℤ) (e : Vec d) (ω : ℤ → ShellField d)
    (x : Vec d) :
    rotContinuousSolution M hR m e ω (matVecMul R x) =
      continuousSolution M m (matVecMul (matTranspose R) e) (envPull R 0 ω) x := by
  have := neZero_of_model M
  obtain ⟨u, hu, -⟩ := existsUnique_isContinuousRep_cube M m 0 m
    (matVecMul (matTranspose R) e) (envPull R 0 ω)
  have h := Continuity.lirep_rotCube_of_cube hR 0 m
    (coeffField_isUniformlyElliptic M.nu_pos m ω (rotCube_isDomain hR 0 m).2.1) e
    (lirot_isContinuousRep_congr (rigidPull_coeffField hR 0 M.nu m ω).symm
      (hb := IsUniformlyElliptic.rigidPull hR (cube_zero_eq_preimage_rotCube hR 0 m)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (rotCube_isDomain hR 0 m).2.1)) hu)
  rw [rotContinuousSolution_eq M hR h, continuousSolution_eq M hu]
  have h0 : matVecMul R (0 : Vec d) = 0 := Matrix.mulVec_zero R
  simp only [h0, neg_zero, add_zero, matVecMul_transpose_matVecMul hR]
  simp [vecDot]

/-- `∇u^R(Rx) = R∇u(x)` for a.e. `x ∈ □_m`, for a field `b = a^{R,0}`. -/
theorem lirot_solutionGrad_rotation [NeZero d] (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (m : ℤ)
    {a b : CoeffField d} (hab : rigidPull R 0 a = b)
    (ha : IsUniformlyElliptic (rotCube R 0 m) a) (hb : IsUniformlyElliptic (cube 0 m) b)
    (e : Vec d) :
    ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) m),
      solutionGrad (rotCube R 0 m) (rotCube_isDomain hR 0 m) a ha e 0 (matVecMul R x) =
        matVecMul R (solutionGrad (cube 0 m) (cube_isDomain 0 m) b hb
          (matVecMul (matTranspose R) e) 0 x) := by
  subst hab
  have hT := cube_zero_eq_preimage_rotCube hR (0 : Vec d) m
  have hg : ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) m),
      (0 : VectorL2 (cube (0 : Vec d) m)) x =
        rigidPullVec R 0 (0 : VectorL2 (rotCube R 0 m)) x := by
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict (cube (0 : Vec d) m)),
      (measurePreserving_cubeMotion hR 0 hT).quasiMeasurePreserving.ae
        (Lp.coeFn_zero (Vec d) 2 (volume.restrict (rotCube R 0 m)))] with x h1 h2
    rw [h1, rigidPullVec, h2]
    exact (Matrix.mulVec_zero (matTranspose R)).symm
  filter_upwards [(solution_rigidPull hR 0 (isOpenBoundedConvexDomain_rotCube hR 0 m)
    (isOpenBoundedConvexDomain_cube_zero m) hT (rotCube_isDomain hR 0 m) (cube_isDomain 0 m)
    ha hb e 0 0 hg).2] with x hx
  rw [hx, matVecMul_matVecMul_transpose hR, add_zero]

end LagrangianIntermittency.Paths
