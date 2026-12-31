module

public import AnomalousScaling.Model.Core.Model
public import AnomalousScaling.Prelim.Defs.Rotation
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Field
import Mathlib.Probability.Independence.InfinitePi

/-!
# The environment `ω^{R,y}`

AZ §5.2 (`sections/05-preliminaries.tex:33`) and Lemma `l.pre.pullback`(b), second part
(`05:46,55`): `ω^{R,y} = (j_k^{R,y})` with `j^{R,y} = Rᵗ j(R(· + y)) R`, `R ∈ O(d)`, has the law
of `ω`, and `a_k(ω)^{R,y} = a_k(ω^{R,y})` everywhere.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ}

/-- `j^{R,y} = Rᵗ j(R(· + y)) R` for one shell. -/
@[expose] noncomputable def shellPull (R : Mat d) (y : Vec d) (j : ShellField d) : ShellField d :=
  ShellField.translate y (conjShell R j)

/-- The environment `ω^{R,y}`. -/
@[expose] noncomputable def envPull (R : Mat d) (y : Vec d) (ω : ℤ → ShellField d) :
    ℤ → ShellField d :=
  fun k ↦ shellPull R y (ω k)

theorem shellPull_apply (R : Mat d) (y : Vec d) (j : ShellField d) (x : Vec d) :
    shellPull R y j x = rigidPull R y (⇑j) x := by
  rw [shellPull, ShellField.translate_apply]
  rfl

theorem measurable_shellPull (R : Mat d) (y : Vec d) : Measurable (shellPull (d := d) R y) :=
  (ShellField.measurable_translate y).comp (measurable_conjShell R)

theorem measurable_envPull (R : Mat d) (y : Vec d) : Measurable (envPull (d := d) R y) :=
  Measurable.of_eval fun k ↦ (measurable_shellPull R y).comp (measurable_pi_apply k)

private theorem shellPull_triadicScale (R : Mat d) (y : Vec d) (γ : ℝ) (k : ℤ)
    (j : ShellField d) :
    shellPull R y (ShellField.triadicScale γ k j) =
      ShellField.triadicScale γ k (shellPull R ((3 : ℝ) ^ (-k) • y) j) := by
  refine ShellField.ext fun x ↦ ?_
  have h : (3 : ℝ) ^ (-k) • matVecMul R (x + y) =
      matVecMul R ((3 : ℝ) ^ (-k) • x + (3 : ℝ) ^ (-k) • y) := by
    rw [← smul_add]
    exact (Matrix.mulVec_smul R _ _).symm
  rw [zpow_neg] at h
  simp only [shellPull_apply, rigidPull, ShellField.triadicScale_apply, zpow_neg, h,
    Matrix.mul_smul, Matrix.smul_mul]

/-- `ω^{R,y}` has the law of `ω` (Assumptions 1.1(i),(ii) and 1.2). -/
theorem map_envPull (M : ABKModel d) (hR : IsRotationInvariant M) {R : Mat d}
    (hRo : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (y : Vec d) :
    M.P.toMeasure.map (envPull R y) = M.P.toMeasure := by
  set μ0 : Measure (ShellField d) := (ShellField.zeroShellLaw M.P).toMeasure with hμ0
  have hconj : μ0.map (conjShell R) = μ0 := by
    have h := hR (matTranspose R) (orthogonal_transpose_mem hRo)
    rwa [show matTranspose (matTranspose R) = R from Matrix.transpose_transpose R] at h
  have hzero : ∀ z : Vec d, μ0.map (shellPull R z) = μ0 := fun z ↦ by
    rw [show shellPull R z = ShellField.translate z ∘ conjShell R from rfl,
      ← Measure.map_map (ShellField.measurable_translate z) (measurable_conjShell R), hconj]
    exact M.J1.stationary z
  have hmarg : ∀ k, M.P.toMeasure.map (fun ω ↦ shellPull R y (ω k)) =
      M.P.toMeasure.map (fun ω ↦ ω k) := fun k ↦ by
    have hk : M.P.toMeasure.map (fun ω ↦ ω k) =
        μ0.map (ShellField.triadicScale M.gamma k) := by
      have h := congrArg ProbabilityMeasure.toMeasure (M.shellPrefix.marginal_scaling k)
      simpa only [hμ0, ShellField.shellMarginalLaw, ProbabilityMeasure.toMeasure_map] using h
    have hs := ShellField.measurable_triadicScale (d := d) M.gamma k
    rw [show (fun ω : ℤ → ShellField d ↦ shellPull R y (ω k)) =
        shellPull R y ∘ fun ω ↦ ω k from rfl,
      ← Measure.map_map (measurable_shellPull R y) (measurable_pi_apply k), hk,
      Measure.map_map (measurable_shellPull R y) hs,
      show shellPull R y ∘ ShellField.triadicScale M.gamma k =
        ShellField.triadicScale M.gamma k ∘ shellPull R ((3 : ℝ) ^ (-k) • y) from
        funext fun j ↦ shellPull_triadicScale R y M.gamma k j,
      ← Measure.map_map hs (measurable_shellPull _ _), hzero]
  have hind := M.shellPrefix.independent
  have hind' : iIndepFun (fun (k : ℤ) (ω : ℤ → ShellField d) ↦ shellPull R y (ω k))
      M.P.toMeasure :=
    hind.comp (fun _ ↦ shellPull R y) fun _ ↦ measurable_shellPull R y
  have h1 := (iIndepFun_iff_map_fun_eq_infinitePi_map (P := M.P.toMeasure)
    (X := fun (k : ℤ) (ω : ℤ → ShellField d) ↦ ω k) fun k ↦ measurable_pi_apply k).1 hind
  have h2 := (iIndepFun_iff_map_fun_eq_infinitePi_map (P := M.P.toMeasure)
    (X := fun (k : ℤ) (ω : ℤ → ShellField d) ↦ shellPull R y (ω k))
    fun k ↦ (measurable_shellPull R y).comp (measurable_pi_apply k)).1 hind'
  rw [show envPull R y = fun (ω : ℤ → ShellField d) k ↦ shellPull R y (ω k) from rfl, h2]
  simp only [hmarg]
  rw [← h1]
  exact Measure.map_id

/-- Moving a cube `□_ℓ` rigidly keeps it inside one origin cube. -/
private theorem exists_scale_rigid_mem (R : Mat d) (y : Vec d) (ell : ℤ) :
    ∃ ell' : ℤ, ∀ x ∈ openCubeSet (originCube d ell),
      matVecMul R (x + y) ∈ openCubeSet (originCube d ell') := by
  have hb : Bornology.IsBounded
      ((fun x ↦ matVecMul R (x + y)) '' openCubeSet (originCube d ell)) := by
    have hc : Continuous fun x : Vec d ↦ matVecMul R (x + y) :=
      (continuous_const.matrix_mulVec (continuous_id.add continuous_const) :
        Continuous fun x : Vec d ↦ R.mulVec (x + y))
    exact (((isBounded_openCubeSet _).isCompact_closure.image hc).isBounded).subset
      (Set.image_mono subset_closure)
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * C) (show (1 : ℝ) < 3 by norm_num)
  refine ⟨n, fun x hx ↦ mem_openCubeSet_originCube_iff.2 fun i ↦ ?_⟩
  have h := (norm_le_pi_norm (matVecMul R (x + y)) i).trans (hC _ ⟨x, hx, rfl⟩)
  rw [Real.norm_eq_abs] at h
  have h' : |matVecMul R (x + y) i| < (1 / 2 : ℝ) * (3 : ℝ) ^ (n : ℤ) := by
    rw [zpow_natCast]
    linarith only [h, hn]
  rw [neg_mul]
  exact abs_lt.1 h'

/-- Orthogonal conjugation does not increase the operator norm. -/
private theorem matrixOperatorNorm_conj_le {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (A : Mat d) :
    matrixOperatorNorm (matTranspose R * A * R) ≤ matrixOperatorNorm A := by
  have hO : ∀ S ∈ Matrix.orthogonalGroup (Fin d) ℝ, matrixOperatorNorm S ≤ 1 := fun S hS ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ le_of_eq ?_
    rw [one_mul]
    exact vecNorm_matVecMul_orthogonal hS v.ofLp
  refine (matrixOperatorNorm_mul_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (matrixOperatorNorm_mul_le _ _)
    (matrixOperatorNorm_nonneg _)).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (hO _ (orthogonal_transpose_mem hR))
    (matrixOperatorNorm_nonneg _)) (hO R hR) (matrixOperatorNorm_nonneg _)
    (mul_nonneg zero_le_one (matrixOperatorNorm_nonneg _))).trans_eq ?_
  rw [one_mul, mul_one]

private theorem lowerTailGood_envPull {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (y : Vec d) {ω : ℤ → ShellField d} (h : Cutoff.LowerTailGood ω) :
    Cutoff.LowerTailGood (envPull R y ω) := by
  intro ell m
  obtain ⟨ell', hell⟩ := exists_scale_rigid_mem R y ell
  have key : ∀ j : ShellField d,
      Cutoff.localCubeControl ell (shellPull R y j) ≤ Cutoff.localCubeControl ell' j := by
    intro j
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨o, rfl⟩
    cases o with
    | none => exact Cutoff.localCubeControl_nonneg _ _
    | some u =>
      set r : ℝ := cubeScaleFactor (originCube d ell) with hr
      set r' : ℝ := cubeScaleFactor (originCube d ell') with hr'
      have hscale : ∀ n : ℤ, openCubeSet (originCube d n) =
          cubeScaleFactor (originCube d n) • openCubeSet (originCube d 0) :=
        fun n ↦ openCubeSet_originCube_eq_smul_originCube_zero n
      have hx : r • u.1 ∈ openCubeSet (originCube d ell) := by
        rw [hscale]; exact Set.smul_mem_smul_set u.2
      have hz := hell _ hx
      rw [hscale] at hz
      obtain ⟨v, hv, hvz⟩ := hz
      have h1 := ShellField.matrixOperatorNorm_apply_le_unitCubeValueNorm
        (ShellField.spatialScale r' j) ⟨v, hv⟩
      rw [ShellField.spatialScale_apply, hr', show cubeScaleFactor (originCube d ell') • v =
        matVecMul R (r • u.1 + y) from hvz] at h1
      change matrixOperatorNorm (ShellField.spatialScale r (shellPull R y j) u.1) ≤ _
      rw [ShellField.spatialScale_apply, shellPull_apply]
      exact (matrixOperatorNorm_conj_le hR _).trans h1
  obtain ⟨C, hC⟩ := h ell' m
  exact ⟨C, fun q ↦ (Finset.sum_le_sum fun r _ ↦ key _).trans (hC q)⟩

private theorem envPull_cancel {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (y : Vec d) (ω : ℤ → ShellField d) :
    envPull (matTranspose R) (-matVecMul R y) (envPull R y ω) = ω := by
  funext k
  refine ShellField.ext fun x ↦ ?_
  have h : matVecMul R (matVecMul (matTranspose R) (x + -matVecMul R y) + y) = x := by
    change R.mulVec ((matTranspose R).mulVec (x + -matVecMul R y) + y) = x
    rw [Matrix.mulVec_add, show R.mulVec ((matTranspose R).mulVec (x + -matVecMul R y)) =
      x + -matVecMul R y from matVecMul_matVecMul_transpose hR _]
    exact neg_add_cancel_right x _
  have h1 : matTranspose (matTranspose R) = R := Matrix.transpose_transpose R
  simp only [envPull, shellPull_apply, rigidPull, h, h1]
  simp only [← Matrix.mul_assoc, orthogonal_mul_transpose hR, Matrix.one_mul]
  rw [Matrix.mul_assoc, orthogonal_mul_transpose hR, Matrix.mul_one]

/-- The exceptional set is invariant under `ω ↦ ω^{R,y}`. -/
theorem lowerTailGood_envPull_iff {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (y : Vec d) (ω : ℤ → ShellField d) :
    Cutoff.LowerTailGood (envPull R y ω) ↔ Cutoff.LowerTailGood ω := by
  refine ⟨fun h ↦ ?_, lowerTailGood_envPull hR y⟩
  have := lowerTailGood_envPull (orthogonal_transpose_mem hR) (-matVecMul R y) h
  rwa [envPull_cancel hR] at this

/-- `a_k(ω)^{R,y} = a_k(ω^{R,y})`, everywhere. -/
theorem rigidPull_coeffField {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (y : Vec d) (ν : ℝ) (k : ℤ) (ω : ℤ → ShellField d) :
    rigidPull R y (coeffField ν k ω) = coeffField ν k (envPull R y ω) := by
  funext x
  have hν : matTranspose R * (ν • (1 : Mat d)) * R = ν • (1 : Mat d) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, orthogonal_transpose_mul hR]
  by_cases h : Cutoff.LowerTailGood ω
  · have h' := (lowerTailGood_envPull_iff hR y ω).2 h
    have hval : ∀ (η : ℤ → ShellField d) (hη : Cutoff.LowerTailGood η) (z : Vec d),
        coeffField ν k η z = ν • (1 : Mat d) + Cutoff.cutoff k ⟨η, hη⟩ z := fun η hη z ↦ by
      rw [coeffField, dite_eq_left hη]
      exact Cutoff.coefficientCutoff_apply ν k ⟨η, hη⟩ z
    rw [rigidPull, hval ω h, hval _ h', Matrix.mul_add, Matrix.add_mul, hν]
    refine congrArg _ ?_
    ext i j
    have hentry : ∀ (A : Mat d), (matTranspose R * A * R) i j =
        ∑ b, ∑ a, R a i * A a b * R b j := fun A ↦ by
      simp only [Matrix.mul_apply, matTranspose, Matrix.transpose_apply, Finset.sum_mul]
    have hterm : ∀ r : ℕ, envPull R y ω (k - r) x i j =
        ∑ b, ∑ a, R a i * ω (k - r) (matVecMul R (x + y)) a b * R b j := fun r ↦ by
      rw [envPull, shellPull_apply, rigidPull, hentry]
    rw [hentry]
    simp only [Cutoff.cutoff_apply_entry, hterm]
    have hs : ∀ a b : Fin d, Summable fun r : ℕ ↦
        R a i * ω (k - r) (matVecMul R (x + y)) a b * R b j :=
      fun a b ↦ ((summable_shell_entry h k _ a b).mul_left _).mul_right _
    rw [Summable.tsum_finsetSum fun b _ ↦ summable_sum fun a _ ↦ hs a b]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Summable.tsum_finsetSum fun a _ ↦ hs a b]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [tsum_mul_right, tsum_mul_left]
  · have h' := mt (lowerTailGood_envPull_iff hR y ω).1 h
    simp only [rigidPull, coeffField, dite_eq_right h, dite_eq_right h']
    exact hν

end AnomalousScaling
