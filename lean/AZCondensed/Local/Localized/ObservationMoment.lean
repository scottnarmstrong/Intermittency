module

public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.structureFunction
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
import AZCondensed.Model.Law.Invariance
import AZCondensed.Model.Solution.InteriorRepresentative
import AZCondensed.Prelim.DirichletMap.Rotation
import AZCondensed.Prelim.Cubes.Geometry
import Algsuperdiff.Section3.Cutoff.Symmetry
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8

/-! # Stationarity of the observation moment

Adapted from `AnomalousScaling/Ext/Increment/RigidMotion.lean`. The cell case uses the cell
identity. For increments the affine constant in the translated Dirichlet solution cancels between
the two point values.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Pointwise

namespace AZCondensed

variable {d : ℕ}

private theorem localized_translateCoeff_eq (M : ABKModel d) (hR : IsRotationInvariant M)
    (z : Vec d) (m : ℤ) (ω : ℤ → ShellField d) :
    DirichletMap.rigidPull 1 z (coeffField M.nu m ω) =
      (fun x ↦ coeffField M.nu m (ShellField.translateSequence z ω) x) := by
  classical
  have hgood := (shellLaw_invariant M hR z (1 : Mat d) (one_mem _)).2.2.1 ω
  funext x
  rw [DirichletMap.rigidPull, show matTranspose (1 : Mat d) = 1 from Matrix.transpose_one,
    Matrix.one_mul, Matrix.mul_one, show matVecMul (1 : Mat d) (x + z) = x + z from Matrix.one_mulVec _]
  unfold coeffField
  by_cases hw : Cutoff.LowerTailGood ω
  · rw [dite_eq_left hw, dite_eq_left (hgood.2 hw)]
    exact (congrArg (fun f : RegCoeffField d ↦ f x)
      (Cutoff.coefficientCutoff_translateCutoffSample M.nu m z ⟨ω, hw⟩)).symm
  · rw [dite_eq_right hw, dite_eq_right (mt hgood.1 hw)]
    rfl

private theorem localized_translate_pointValues (M : ABKModel d) (hR : IsRotationInvariant M)
    (z : Vec d) (m : ℤ) (ω : ℤ → ShellField d) (ξ : Vec d) :
    Set.EqOn (fun x ↦ shrinkingAverageLimit (harmonicCubeFun M z m ω ξ) (x + z))
      (fun x ↦ shrinkingAverageLimit (harmonicCubeFun M 0 m (ShellField.translateSequence z ω) ξ) x +
        vecDot ξ z) (cube 0 m) := by
  let : NeZero d := neZero_of_model M
  have hone : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hid (y : Vec d) : matVecMul (1 : Mat d) y = y := Matrix.one_mulVec y
  have hrot : rotCube (1 : Mat d) z m = cube z m := by
    rw [rotCube, show matVecMul (1 : Mat d) = id from funext hid, Set.image_id]
  have hpre : cube (0 : Vec d) m = (fun x ↦ matVecMul (1 : Mat d) (x + z)) ⁻¹' cube z m := by
    rw [← hrot]
    exact DirichletMap.cube_zero_eq_preimage_rotCube hone z m
  have hmp := DirichletMap.measurePreserving_cubeMotion hone z hpre
  let ω' := ShellField.translateSequence z ω
  let U := cube z m
  let V := cube (0 : Vec d) m
  let a : CoeffField d := coeffField M.nu m ω
  have hu : IsOpen U ∧ Bornology.IsBounded U := ⟨(Model.cube_isDomain z m).1,
    (Model.cube_isDomain z m).2.1⟩
  let ha : IsUniformlyElliptic U a := coeffField_isUniformlyElliptic M.nu_pos m ω hu.2
  have hpull : (fun x ↦ harmonicCubeFun M z m ω ξ (x + z)) =ᵐ[volume.restrict V]
      fun x ↦ harmonicCubeFun M 0 m ω' ξ x + vecDot ξ z := by
    have hA : IsUniformlyElliptic (rotCube (1 : Mat d) z m) a := by
      rw [hrot]
      exact ha
    have hleft (S : Set (Vec d)) (hS : IsOpen S ∧ Bornology.IsBounded S)
        (hA : IsUniformlyElliptic S a) (he : S = cube z m) :
        solutionFun S hS a hA ξ 0 = harmonicCubeFun M z m ω ξ := by
      subst S
      rfl
    have hright (b : CoeffField d) (hb : IsUniformlyElliptic (cube (0 : Vec d) m) b)
        (he : b = fun x ↦ coeffField M.nu m ω' x) :
        solutionFun (cube (0 : Vec d) m) ⟨(Model.cube_isDomain 0 m).1, (Model.cube_isDomain 0 m).2.1⟩
          b hb ξ 0 = harmonicCubeFun M 0 m ω' ξ := by
      subst b
      rfl
    have h := DirichletMap.solutionFun_rigidPull hone z m hA ξ
    dsimp only at h
    rw [show matTranspose (1 : Mat d) = 1 from Matrix.transpose_one] at h
    simp only [hid, hleft _ _ hA hrot] at h
    rw [hright _ _ (localized_translateCoeff_eq M hR z m ω)] at h
    exact h
  obtain ⟨hc, hae⟩ := harmonicCubeFun_continuousRepresentative M z m ω ξ
  obtain ⟨hc', hae'⟩ := harmonicCubeFun_continuousRepresentative M 0 m ω' ξ
  refine eqOn_of_continuousOn_of_ae_eq (Model.cube_isDomain 0 m).1
    (hc.comp (continuous_id.add continuous_const).continuousOn ?_) (hc'.add continuousOn_const) ?_
  · intro x hx
    change x ∈ cube (0 : Vec d) m at hx
    rw [hpre] at hx
    simpa only [Set.mem_preimage, hid] using hx
  · filter_upwards [hmp.quasiMeasurePreserving.ae hae, hae', hpull] with x hx hx' hsol
    simp only [hid] at hx
    change harmonicCubeFun M z m ω ξ (x + z) = harmonicCubeFun M 0 m ω' ξ x + vecDot ξ z at hsol
    change shrinkingAverageLimit (harmonicCubeFun M z m ω ξ) (x + z) =
      shrinkingAverageLimit (harmonicCubeFun M 0 m ω' ξ) x + vecDot ξ z
    rw [hx, hx', hsol]

private theorem localized_inc_endpoints {n m : ℤ} (hm : n + 2 ≤ m)
    {y e' : Vec d} (hy : y ∈ cube 0 (m - 2)) (he' : Book.Ch02.vecNorm e' = 1)
    (rv : {rv : ℝ × Vec d // (3 : ℝ) ^ (n - 2) < rv.1 ∧ rv.1 ≤ (3 : ℝ) ^ (n - 1) ∧
      rv.2 ∈ cube 0 0}) :
    let x := y + (3 : ℝ) ^ n • rv.1.2
    x ∈ cube 0 m ∧ x + rv.1.1 • e' ∈ cube 0 m := by
  intro x
  let r := rv.1.1
  have hr : 0 < r := (zpow_pos (show (0 : ℝ) < 3 by norm_num) _).trans rv.2.1
  have he (j : Fin d) : |e' j| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm e' j).trans
      ((Algsuperdiff.Section3.Provider.Diffusivity.Corrector.norm_le_vecNorm e').trans_eq he')
  have hp : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ (m - 2) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hq : (3 : ℝ) ^ (n - 1) ≤ (3 : ℝ) ^ (m - 2) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hm' : (3 : ℝ) ^ m = 9 * (3 : ℝ) ^ (m - 2) := by
    rw [show m = m - 2 + 2 by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
    ring
  have hbound (j : Fin d) : |x j| ≤ (3 : ℝ) ^ (m - 2) := by
    have hy' := (Prelim.mem_cube_iff_coord.1 hy j)
    have hυ := (Prelim.mem_cube_iff_coord.1 rv.2.2.2 j)
    simp only [Pi.zero_apply, sub_zero, zpow_zero, mul_one] at hy' hυ
    calc
      _ ≤ |y j| + (3 : ℝ) ^ n * |rv.1.2 j| := by
        simpa only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_mul,
          abs_of_pos (zpow_pos (show (0 : ℝ) < 3 by norm_num) n)] using
          abs_add_le (y j) ((3 : ℝ) ^ n * rv.1.2 j)
      _ ≤ _ := by
        have h := mul_le_mul hp hυ.le (abs_nonneg _) (by positivity)
        linarith only [hy', h]
  rw [Prelim.mem_cube_iff_coord, Prelim.mem_cube_iff_coord]
  simp only [Pi.zero_apply, sub_zero]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [hm']
    linarith only [hbound j, zpow_pos (show (0 : ℝ) < 3 by norm_num) (m - 2)]
  · have h := abs_add_le (x j) (r * e' j)
    rw [abs_mul, abs_of_pos hr] at h
    have hc := mul_le_mul_of_nonneg_left (he j) hr.le
    change |x j + r * e' j| < _
    rw [hm']
    linarith only [h, hc, hbound j, rv.2.2.1, hq,
      zpow_pos (show (0 : ℝ) < 3 by norm_num) (m - 2)]

private theorem localized_increment_vector_translate
    (M : ABKModel d) (hR : IsRotationInvariant M) {n m : ℤ} (hm : n + 2 ≤ m)
    (z y e' : Vec d) (hy : y ∈ cube 0 (m - 2)) (he' : Book.Ch02.vecNorm e' = 1)
    (rv : {rv : ℝ × Vec d // (3 : ℝ) ^ (n - 2) < rv.1 ∧ rv.1 ≤ (3 : ℝ) ^ (n - 1) ∧
      rv.2 ∈ cube 0 0}) (ω : ℤ → ShellField d) :
    observationVector M n e' (some rv) z m (z + y) ω =
      observationVector M n e' (some rv) 0 m y (ShellField.translateSequence z ω) := by
  funext l
  let ξ : Vec d := Pi.single l 1
  let u := shrinkingAverageLimit (harmonicCubeFun M z m ω ξ)
  let v := shrinkingAverageLimit (harmonicCubeFun M 0 m (ShellField.translateSequence z ω) ξ)
  let t := y + (3 : ℝ) ^ n • rv.1.2
  let b := rv.1.1 • e'
  obtain ⟨h₁, h₂⟩ := localized_inc_endpoints hm hy he' rv
  have heq := localized_translate_pointValues M hR z m ω ξ
  have ht : u (t + z) = v t + vecDot ξ z := heq h₁
  have htb : u (t + b + z) = v (t + b) + vecDot ξ z := heq h₂
  have hbase : z + y + (3 : ℝ) ^ n • rv.1.2 = t + z := by dsimp [t]; abel
  change (u ((z + y + (3 : ℝ) ^ n • rv.1.2) + b) - u (z + y + (3 : ℝ) ^ n • rv.1.2)) / rv.1.1 =
    (v (t + b) - v t) / rv.1.1
  rw [hbase, add_right_comm t z b, ht, htb]
  ring

private theorem localized_increment_moment_stationary (M : ABKModel d) (hR : IsRotationInvariant M)
    {n m : ℤ} (hm : n + 2 ≤ m) (p : ℝ) (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1)
    (rv : {rv : ℝ × Vec d // (3 : ℝ) ^ (n - 2) < rv.1 ∧ rv.1 ≤ (3 : ℝ) ^ (n - 1) ∧
      rv.2 ∈ cube 0 0}) (z : Fin d → ℤ) :
    observationMoment M n e' (some rv) p m z = observationMoment M n e' (some rv) p m 0 := by
  let x : Vec d := (3 : ℝ) ^ (m - 2) • fun i ↦ (z i : ℝ)
  let T := ShellField.translateSequence x
  let X (z : Vec d) (ω : ℤ → ShellField d) := ENNReal.ofReal (latticeAverage z n (m - 2)
    fun y ↦ Book.Ch02.vecNorm (observationVector M n e' (some rv) z m y ω) ^ p)
  have h0 : ((3 : ℝ) ^ (m - 2) • fun i ↦ ((0 : Fin d → ℤ) i : ℝ)) = (0 : Vec d) := by
    ext i
    simp
  have hmove (ω : ℤ → ShellField d) : X x ω = X 0 (T ω) := by
    unfold X latticeAverage
    apply congrArg ENNReal.ofReal
    apply congrArg (fun s : ℝ ↦ s / ((cellIndex d n (m - 2)).ncard : ℝ))
    apply finsum_congr
    intro b
    apply finsum_congr
    intro hb
    let y : Vec d := (3 : ℝ) ^ n • fun j ↦ (b j : ℝ)
    have hy : y ∈ cube (0 : Vec d) (m - 2) := by
      rw [cube, zero_vadd]
      exact hb
    simpa only [zero_add] using congrArg (fun v ↦ Book.Ch02.vecNorm v ^ p)
      (localized_increment_vector_translate M hR hm x y e' hy he' rv ω)
  have hcancel (y : Vec d) (ω : ℤ → ShellField d) :
      ShellField.translateSequence (-y) (ShellField.translateSequence y ω) = ω := by
    funext k
    apply ShellField.ext
    intro q
    simp only [ShellField.translateSequence_apply, ShellField.translate_apply, add_assoc,
      neg_add_cancel, add_zero]
  let e : (ℤ → ShellField d) ≃ᵐ (ℤ → ShellField d) :=
    { toFun := T
      invFun := ShellField.translateSequence (-x)
      left_inv := hcancel x
      right_inv := fun ω ↦ by simpa only [neg_neg] using hcancel (-x) ω
      measurable_toFun := ShellField.measurable_translateSequence x
      measurable_invFun := ShellField.measurable_translateSequence (-x) }
  have hmp := (shellLaw_invariant M hR x (1 : Mat d) (one_mem _)).1
  unfold observationMoment
  simp only [h0]
  change (∫⁻ ω, X x ω ∂M.P.toMeasure) = ∫⁻ ω, X 0 ω ∂M.P.toMeasure
  simp_rw [hmove]
  exact hmp.lintegral_comp_emb e.measurableEmbedding (X 0)

/-- Equation (6.3). The observation moment is independent of the admissible centre and in the cell
case equals the normalized cell moment. -/
theorem observationMoment_eq_of_inputs
    (cell_observation_moment_eq : ∀ {d : ℕ} (M : ABKModel d) (γ cstar : ℝ)
      (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
      (n m : ℤ) (z : Fin d → ℤ) (e e' : Vec d) (_hm : n + 2 ≤ m)
      (_he : Book.Ch02.vecNorm e = 1) (_he' : e' ≠ 0) (p : ℝ) (_hp : 1 ≤ p),
      observationMoment M n e' none p m z =
        ENNReal.ofReal (Book.Ch02.vecNorm e' ^ p) * structureFunction M n e e' p m)
    (d : ℕ) (γ cstar : ℝ) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    (n m : ℤ) (hm : n + 2 ≤ m) (p : ℝ) (hp : 2 ≤ p)
    (_hp' : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ))
    (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1)
    (obs : Observation d n)
    (z : Fin d → ℤ) :
    observationMoment M n e' obs p m z = observationMoment M n e' obs p m 0 ∧
    (∀ e : Vec d, Book.Ch02.vecNorm e = 1 →
      observationMoment M n e' none p m z = structureFunction M n e e' p m) := by
  have he0 : e' ≠ 0 := by
    intro he
    simp only [he, Book.Ch02.vecNorm, WithLp.toLp_zero, norm_zero, zero_ne_one] at he'
  have hcell (z : Fin d → ℤ) (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
      observationMoment M n e' none p m z = structureFunction M n e e' p m := by
    rw [cell_observation_moment_eq M γ cstar hM hR n m z e e' hm he he0 p (by linarith only [hp]),
      he', Real.one_rpow, ENNReal.ofReal_one, one_mul]
  refine ⟨?_, hcell z⟩
  cases obs with
  | none => rw [hcell z e' he', hcell 0 e' he']
  | some rv => exact localized_increment_moment_stationary M hR hm p e' he' rv z

end AZCondensed
