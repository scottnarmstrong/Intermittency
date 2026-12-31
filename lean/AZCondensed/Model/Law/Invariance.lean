module

public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import Algsuperdiff.Section3.Cutoff.Control
public import Algsuperdiff.Assumptions.ShellField.SequenceLaw
import Algsuperdiff.Section3.Cutoff.Symmetry
import Mathlib.Probability.Independence.InfinitePi

/-! # Invariance of the full shell law and convergence carrier

Adapted from `AnomalousScaling/Prelim/Pullback/Environment.lean` and
`AnomalousScaling/Model/Core/Facts.lean`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix.Norms.Elementwise Pointwise

namespace AZCondensed

variable {d : ℕ}

/-- The action of an orthogonal matrix on the full environment. -/
@[expose] noncomputable def rotateEnvironment (R : Mat d) (ω : ℤ → ShellField d) :
    ℤ → ShellField d :=
  fun k ↦ conjShell R (ω k)

/-- Evaluation of the shell conjugation. -/
theorem conjShell_apply (R : Mat d) (j : ShellField d) (x : Vec d) :
    conjShell R j x = matTranspose R * j (matVecMul R x) * R := rfl

/-- The conjugation is continuous in the local `C²` topology. -/
theorem continuous_conjShell (R : Mat d) : Continuous (conjShell R) := by
  have hD := ContinuousMap.continuous_precomp (Z := Mat d) (ShellField.rotateDomainMap R)
  have hD' := ContinuousMap.continuous_precomp (Z := Vec d →L[ℝ] Mat d)
    (ShellField.rotateDomainMap R)
  have hD'' := ContinuousMap.continuous_precomp (Z := Vec d →L[ℝ] (Vec d →L[ℝ] Mat d))
    (ShellField.rotateDomainMap R)
  have h : Continuous (ShellField.rotateAmbient (d := d) R) :=
    ((ContinuousMap.continuous_postcomp (ShellField.rotateValueMap R)).comp
        (hD.comp continuous_fst)).prodMk
      (((ContinuousMap.continuous_postcomp (ShellField.rotateDerivativeContinuousMap R)).comp
          (hD'.comp continuous_snd.fst)).prodMk
        ((ContinuousMap.continuous_postcomp
            (ShellField.rotateSecondDerivativeContinuousMap R)).comp
          (hD''.comp continuous_snd.snd)))
  exact Continuous.subtype_mk (h.comp continuous_subtype_val) fun j ↦ (conjShell R j).2

private theorem conjShell_triadicScale (R : Mat d) (γ : ℝ) (k : ℤ) (j : ShellField d) :
    conjShell R (ShellField.triadicScale γ k j) =
      ShellField.triadicScale γ k (conjShell R j) := by
  refine ShellField.ext fun x ↦ ?_
  simp only [conjShell_apply, ShellField.triadicScale_apply, Matrix.mul_smul, Matrix.smul_mul]
  change _ = _ • (matTranspose R * j (R.mulVec (((3 : ℝ) ^ k)⁻¹ • x)) * R)
  rw [Matrix.mulVec_smul]
  rfl

private theorem transpose_mem_orthogonal {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    matTranspose R ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
  (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).2
    ((Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hR)

private theorem map_rotateEnvironment (M : ABKModel d) (hI : IsRotationInvariant M)
    {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    M.P.toMeasure.map (rotateEnvironment R) = M.P.toMeasure := by
  let μ₀ := (ShellField.zeroShellLaw M.P).toMeasure
  have hconj : μ₀.map (conjShell R) = μ₀ := by
    have h := hI (matTranspose R) (transpose_mem_orthogonal hR)
    rwa [show matTranspose (matTranspose R) = R from Matrix.transpose_transpose R] at h
  have hc := (continuous_conjShell R).measurable
  have hmarg (k : ℤ) : M.P.toMeasure.map (fun ω ↦ conjShell R (ω k)) =
      M.P.toMeasure.map (fun ω ↦ ω k) := by
    have hk : M.P.toMeasure.map (fun ω ↦ ω k) =
        μ₀.map (ShellField.triadicScale M.gamma k) := by
      have h := congrArg ProbabilityMeasure.toMeasure (M.shellPrefix.marginal_scaling k)
      simpa only [μ₀, ShellField.shellMarginalLaw, ProbabilityMeasure.toMeasure_map] using h
    have hs := ShellField.measurable_triadicScale (d := d) M.gamma k
    rw [show (fun ω : ℤ → ShellField d ↦ conjShell R (ω k)) =
        conjShell R ∘ fun ω ↦ ω k from rfl,
      ← Measure.map_map hc (measurable_pi_apply k), hk, Measure.map_map hc hs,
      show conjShell R ∘ ShellField.triadicScale M.gamma k =
        ShellField.triadicScale M.gamma k ∘ conjShell R from
        funext fun j ↦ conjShell_triadicScale R M.gamma k j,
      ← Measure.map_map hs hc, hconj]
  have h1 := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun k : ℤ ↦ ShellField.measurable_shellCoordinate k)).mp M.shellPrefix.independent
  have h2 := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun k : ℤ ↦ hc.comp (ShellField.measurable_shellCoordinate k))).mp
      (M.shellPrefix.independent.comp (fun _ ↦ conjShell R) fun _ ↦ hc)
  calc
    M.P.toMeasure.map (rotateEnvironment R) = Measure.infinitePi
        (fun k : ℤ ↦ M.P.toMeasure.map (fun ω ↦ conjShell R (ω k))) := h2
    _ = Measure.infinitePi (fun k : ℤ ↦ M.P.toMeasure.map (fun ω ↦ ω k)) := by
      simp only [hmarg]
    _ = M.P.toMeasure := h1.symm.trans Measure.map_id

private theorem exists_scale_rotate_mem (R : Mat d) (ell : ℤ) :
    ∃ ell' : ℤ, ∀ x ∈ openCubeSet (originCube d ell),
      matVecMul R x ∈ openCubeSet (originCube d ell') := by
  have hb : Bornology.IsBounded ((matVecMul R) '' openCubeSet (originCube d ell)) := by
    have hc : Continuous (matVecMul R) := (ShellField.matVecContinuousLinearMap R).continuous
    exact (((isBounded_openCubeSet _).isCompact_closure.image hc).isBounded).subset
      (Set.image_mono subset_closure)
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * C) (show (1 : ℝ) < 3 by norm_num)
  refine ⟨n, fun x hx ↦ mem_openCubeSet_originCube_iff.2 fun i ↦ ?_⟩
  have h := (norm_le_pi_norm (matVecMul R x) i).trans (hC _ ⟨x, hx, rfl⟩)
  rw [Real.norm_eq_abs] at h
  have h' : |matVecMul R x i| < (1 / 2 : ℝ) * (3 : ℝ) ^ (n : ℤ) := by
    rw [zpow_natCast]
    linarith only [h, hn]
  rw [neg_mul]
  exact abs_lt.1 h'

private theorem lowerTailGood_rotateEnvironment (R : Mat d) {ω : ℤ → ShellField d}
    (h : Cutoff.LowerTailGood ω) : Cutoff.LowerTailGood (rotateEnvironment R ω) := by
  intro ell m
  obtain ⟨ell', hell⟩ := exists_scale_rotate_mem R ell
  let B := matrixOperatorNorm (matTranspose R) * matrixOperatorNorm R
  have hB : 0 ≤ B := mul_nonneg (matrixOperatorNorm_nonneg _) (matrixOperatorNorm_nonneg _)
  have key (j : ShellField d) :
      Cutoff.localCubeControl ell (conjShell R j) ≤ B * Cutoff.localCubeControl ell' j := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨o, rfl⟩
    cases o with
    | none => exact mul_nonneg hB (Cutoff.localCubeControl_nonneg _ _)
    | some u =>
      let r := cubeScaleFactor (originCube d ell)
      let r' := cubeScaleFactor (originCube d ell')
      have hx : r • u.1 ∈ openCubeSet (originCube d ell) := by
        rw [openCubeSet_originCube_eq_smul_originCube_zero]
        exact Set.smul_mem_smul_set u.2
      have hz := hell _ hx
      rw [openCubeSet_originCube_eq_smul_originCube_zero] at hz
      obtain ⟨v, hv, hvz⟩ := hz
      have h1 := ShellField.matrixOperatorNorm_apply_le_unitCubeValueNorm
        (ShellField.spatialScale r' j) ⟨v, hv⟩
      rw [ShellField.spatialScale_apply, show r' • v = matVecMul R (r • u.1) from hvz] at h1
      change matrixOperatorNorm (ShellField.spatialScale r (conjShell R j) u.1) ≤ _
      rw [ShellField.spatialScale_apply, conjShell_apply]
      refine (matrixOperatorNorm_mul_le _ _).trans ?_
      calc
        _ ≤ (matrixOperatorNorm (matTranspose R) *
              matrixOperatorNorm (j (matVecMul R (r • u.1)))) * matrixOperatorNorm R :=
          mul_le_mul_of_nonneg_right (matrixOperatorNorm_mul_le _ _) (matrixOperatorNorm_nonneg _)
        _ = B * matrixOperatorNorm (j (matVecMul R (r • u.1))) := by dsimp [B]; ring
        _ ≤ B * Cutoff.localCubeControl ell' j := mul_le_mul_of_nonneg_left h1 hB
  obtain ⟨C, hC⟩ := h ell' m
  obtain ⟨D, hD⟩ := exists_nat_ge (B * (C : ℝ))
  refine ⟨D, fun q ↦ ?_⟩
  calc
    Cutoff.lowerTailPartialSum ell m q (rotateEnvironment R ω) ≤
        ∑ r ∈ Finset.range q, B * Cutoff.localCubeControl ell' (ω (m - r)) :=
      Finset.sum_le_sum fun r _ ↦ key _
    _ = B * Cutoff.lowerTailPartialSum ell' m q ω := (Finset.mul_sum _ _ _).symm
    _ ≤ B * C := mul_le_mul_of_nonneg_left (hC q) hB
    _ ≤ D := hD

private theorem rotateEnvironment_cancel {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (ω : ℤ → ShellField d) :
    rotateEnvironment (matTranspose R) (rotateEnvironment R ω) = ω := by
  have h1 : matTranspose (matTranspose R) = R := Matrix.transpose_transpose R
  have h2 : R * matTranspose R = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 hR
  funext k
  refine ShellField.ext fun x ↦ ?_
  have h3 : matVecMul R (matVecMul (matTranspose R) x) = x := by
    change R.mulVec ((matTranspose R).mulVec x) = x
    rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  simp only [rotateEnvironment, conjShell_apply, h1, h3]
  change R * (matTranspose R * ω k x * R) * matTranspose R = ω k x
  calc
    _ = (R * matTranspose R) * ω k x * (R * matTranspose R) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [h2, Matrix.one_mul, Matrix.mul_one]

/-- Section 2.1 (law invariance). Translations and orthogonal conjugations of the environment
preserve its law and the entire lower-tail convergence event. -/
theorem shellLaw_invariant (M : ABKModel d) (hI : IsRotationInvariant M)
    (y : Vec d) (R : Mat d) (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    MeasurePreserving (ShellField.translateSequence y) M.P.toMeasure M.P.toMeasure ∧
    MeasurePreserving (rotateEnvironment R) M.P.toMeasure M.P.toMeasure ∧
    (∀ ω, Cutoff.LowerTailGood (ShellField.translateSequence y ω) ↔ Cutoff.LowerTailGood ω) ∧
    (∀ ω, Cutoff.LowerTailGood (rotateEnvironment R ω) ↔ Cutoff.LowerTailGood ω) := by
  refine ⟨⟨ShellField.measurable_translateSequence y, Cutoff.sequenceLaw_stationary M y⟩,
    ⟨Measurable.of_eval fun k ↦ (continuous_conjShell R).measurable.comp
      (ShellField.measurable_shellCoordinate k), map_rotateEnvironment M hI hR⟩, ?_, ?_⟩
  · intro ω
    refine ⟨fun h ↦ ?_, Cutoff.lowerTailGood_translate y⟩
    have he : ShellField.translateSequence (-y) (ShellField.translateSequence y ω) = ω := by
      funext k
      refine ShellField.ext fun x ↦ ?_
      simp only [ShellField.translateSequence_apply, ShellField.translate_apply, add_assoc,
        neg_add_cancel, add_zero]
    rw [← he]
    exact Cutoff.lowerTailGood_translate (-y) h
  · intro ω
    refine ⟨fun h ↦ ?_, lowerTailGood_rotateEnvironment R⟩
    rw [← rotateEnvironment_cancel hR ω]
    exact lowerTailGood_rotateEnvironment (matTranspose R) h

end AZCondensed
