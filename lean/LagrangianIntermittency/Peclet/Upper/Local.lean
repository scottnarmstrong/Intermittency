module

public import LagrangianIntermittency.Peclet.Stream.Defs
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.Defs.solutionFun
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Prelim.Defs.Seminorms
import LagrangianIntermittency.Peclet.Gradient.Main
import LagrangianIntermittency.Peclet.Holder.Main
import LagrangianIntermittency.Peclet.Upper.Rescale
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.FirstOrder.Defs.Displays
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.Exports.ABKInputsP3

/-!
# The local gradient estimate of Theorem 3.13, Step 3 (`sections/05:77-80`, `(e.pe.local)`)

The solution `u_m[ξ]` restricted to `z + □_{l+1}` is a weak solution of `-∇·a_m∇u = 0`; after the
rescaling `x ↦ 3^l x + z` and the removal of the constant skew part `a_m(z) - ν I` it solves
`-∇·(I + b)∇v = 0` in `□_1` with `b(0) = 0` and Hölder seminorm `θ_z` (`streamTheta`) of order `γ/2`.
Lemma 5.1 (`ligrad_gradient_le`) with `α = γ/2` bounds `|∇v|` on `□_0`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Algsuperdiff.Section4.Support
  Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Pointwise

namespace LagrangianIntermittency

variable {d : ℕ}

/-- **`(e.pe.local)`**: `|∇u_m[ξ]| ≤ C e^{2C/γ} (1+θ_z)^{1+d/γ} 3^{-l} ‖u - (u)‖_{L̲²(z+□_{l+1})}`
almost everywhere on `z + □_l`. -/
theorem lipeu_local (d : ℕ) [NeZero d] : ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (m l : ℤ) (z : Vec d)
    (ω : ℤ → ShellField d) (ξ : Vec d), M.gamma ≤ 2 → cube z (l + 1) ⊆ cube 0 m →
    streamTheta M l m z ω ≠ ⊤ →
    ∀ᵐ x ∂volume.restrict (cube z l),
      vecNorm (solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 x) ≤
      C * Real.exp (2 * C / M.gamma) * (1 + (streamTheta M l m z ω).toReal) ^ (1 + (d : ℝ) / M.gamma) *
        (3 : ℝ) ^ (-l) * normalizedL2On (cube z (l + 1)) (fun y ↦
          TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
            (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 y -
          volumeAverage (cube z (l + 1)) (TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m)
            (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω
              (cube_isDomain 0 m).2.1) ξ 0)) := by
  obtain ⟨C, hC, hlig⟩ := ligrad_gradient_le d
  refine ⟨C, hC, fun M m l z ω ξ hγ2 hsub hθ ↦ ?_⟩
  set ν := M.nu with hν
  set γ := M.gamma with hγ
  have hν0 : 0 < ν := M.nu_pos
  have hγ0 : 0 < γ := M.shellPrefix.gamma_pos
  set a := coeffField ν m ω with ha
  have hell := coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1
  -- the global solution and its restriction to `z + □_{l+1}`
  have hDom : IsOpenBoundedConvexDomain (cube (0 : Vec d) m) := (compare_cube_domain 0 m).1
  obtain ⟨u0, -, hu0, hg0, hsol⟩ := Weighted.exists_h1_of_isWeakSolution hDom
    ((eq_solution_iff _ (cube_isDomain 0 m) a hell ξ 0 _).1 rfl)
  have hsol0 : IsDivFormWeakSolutionOn a (cube (0 : Vec d) m) u0 0 := fun φ ↦
    (hsol φ).trans (congrArg Neg.neg (integral_congr_ae (by
      filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict (cube (0 : Vec d) m))] with x hx
      rw [hx])))
  have hV : IsOpenBoundedConvexDomain (cube z (l + 1)) := (compare_cube_domain z (l + 1)).1
  have hopen : IsOpen (cube z (l + 1)) := hV.isOpen
  have hu1 := Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict hopen hsub hsol0
  set u1 := u0.restrict hopen hsub with hu1def
  -- remove the constant skew part `H = a(z) - ν I`
  set H : Mat d := a z - ν • (1 : Mat d) with hH
  have hHs : matTranspose H = -H := by
    ext i j
    have h1 := coeffField_add_swap ν m ω z i j
    have h2 : (1 : Mat d) j i = (1 : Mat d) i j := by
      rw [← Matrix.transpose_apply (1 : Mat d), Matrix.transpose_one]
    simp only [hH, matTranspose, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.neg_apply, h2]
    linarith
  have hs1 := FirstOrder.isDivFormWeakSolutionOn_sub_const_skew hV (compare_isUniformlyElliptic_mono hell hsub)
    hHs hu1
  have hs2 : IsDivFormWeakSolutionOn (fun y ↦ ν⁻¹ • (a y - H)) (cube z (l + 1)) u1 0 := fun φ ↦ by
    have h := hs1 φ
    have h0 : ∀ (W : Set (Vec d)) (g : Vec d → Vec d),
        ∫ x in W, vecDot ((0 : Vec d → Vec d) x) (g x) = 0 := fun W g ↦ by simp [vecDot]
    simp only [h0, neg_zero] at h ⊢
    simp only [smul_matVecMul, vecDot_smul_left, integral_const_mul]
    exact mul_eq_zero_of_right _ h
  -- rescale to the unit cube
  have hpos : (0 : ℝ) < (3 : ℝ) ^ l := zpow_pos (by norm_num) l
  obtain ⟨v, hv, hvg, hvsol⟩ := lipeu_rescale hpos z (by rw [← lipeu_cube_eq, add_comm]) u1
  have hvs := hvsol _ hs2
  -- the field `b`, its skew symmetry and Hölder seminorm
  set α : ℝ := γ / 2 with hα
  have hα0 : 0 < α := by positivity
  have hα1 : α ≤ 1 := by linarith
  set θ : ℝ := (streamTheta M l m z ω).toReal with hθdef
  have hθ0 : 0 ≤ θ := ENNReal.toReal_nonneg
  set T : Vec d → Vec d := fun x ↦ (3 : ℝ) ^ l • x + z with hT
  set b : Vec d → Mat d := fun x ↦ ν⁻¹ • (a (T x) - a z) with hb
  have hbT : ∀ x, (1 : Mat d) + b x = ν⁻¹ • (a (T x) - H) := fun x ↦ by
    ext i j
    simp only [hb, hH, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    field_simp
    ring
  have hswap : ∀ (y : Vec d) (i j : Fin d), a y i j + a y j i = 2 * ν * (1 : Mat d) i j :=
    fun y i j ↦ coeffField_add_swap ν m ω y i j
  have hskew : ∀ x ∈ cube (0 : Vec d) 1, matTranspose (b x) = -b x := fun x _ ↦ by
    ext i j
    have hxy : a (T x) j i - a z j i = -(a (T x) i j - a z i j) := by
      linarith [hswap (T x) i j, hswap z i j]
    simp only [hb, matTranspose, Matrix.transpose_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul, Matrix.neg_apply, hxy]
    ring
  have hb0 : b 0 = 0 := by simp [hb, hT]
  have hmem : ∀ x ∈ cube (0 : Vec d) 1, T x ∈ cube z (l + 1) := fun x hx ↦ by
    rw [add_comm l 1, lipeu_cube_eq z 1 l, mem_translateSet_iff_sub_mem]
    exact ⟨x, hx, by simp [hT]⟩
  have hsmM : ∀ (c : ℝ) (A : Mat d), matrixOperatorNorm (c • A) = |c| * matrixOperatorNorm A :=
    fun c A ↦ by unfold matrixOperatorNorm; rw [map_smul, norm_smul, Real.norm_eq_abs]
  have hsmV : ∀ (c : ℝ) (w : Vec d), vecNorm (c • w) = |c| * vecNorm w := fun c w ↦ by
    simp [vecNorm, norm_smul]
  have hs3 : ((3 : ℝ) ^ l) ^ α = (3 : ℝ) ^ (γ * l / 2) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), hα]; congr 1; ring
  have hs0 : 0 < (3 : ℝ) ^ (γ * l / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hHold : ∀ x ∈ cube (0 : Vec d) 1, ∀ y ∈ cube (0 : Vec d) 1,
      matrixOperatorNorm (b x - b y) ≤ θ * vecNorm (x - y) ^ α := by
    intro x hx y hy
    have hbxy : b x - b y = ν⁻¹ • (a (T x) - a (T y)) := by
      simp only [hb, ← smul_sub]; congr 1; abel
    rw [hbxy, hsmM, abs_of_pos (inv_pos.2 hν0)]
    by_cases hxy : x = y
    · subst hxy
      simp [vecNorm, Real.zero_rpow hα0.ne']
    · have hr : vecNorm (T x - T y) = (3 : ℝ) ^ l * vecNorm (x - y) := by
        have : T x - T y = (3 : ℝ) ^ l • (x - y) := by simp [hT, smul_sub]
        rw [this, hsmV, abs_of_pos hpos]
      have hv0 : 0 < vecNorm (x - y) := by
        refine lt_of_le_of_ne (vecNorm_nonneg _) fun h0 ↦ hxy ?_
        have h1 := norm_eq_zero.1 (show ‖(WithLp.toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ = 0 from h0.symm)
        exact sub_eq_zero.1 (WithLp.toLp_injective 2 (by simpa using h1))
      have hle : ENNReal.ofReal (matrixOperatorNorm (a (T x) - a (T y)) / vecNorm (T x - T y) ^ α) ≤
          holderSeminorm α (cube z (l + 1)) (fun x ↦ a x) :=
        le_iSup₂_of_le (T x) (hmem x hx) (le_iSup₂_of_le (T y) (hmem y hy) le_rfl)
      have hθge : ENNReal.ofReal (ν⁻¹ * (3 : ℝ) ^ (γ * l / 2) *
          (matrixOperatorNorm (a (T x) - a (T y)) / vecNorm (T x - T y) ^ α)) ≤
          streamTheta M l m z ω := by
        rw [ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul' le_rfl hle
      have h1 := (ENNReal.ofReal_le_iff_le_toReal hθ).1 hθge
      rw [hr, Real.mul_rpow hpos.le hv0.le, hs3] at h1
      have h2 : 0 < vecNorm (x - y) ^ α := Real.rpow_pos_of_pos hv0 _
      rw [← hθdef] at h1
      have h3 : ν⁻¹ * (3 : ℝ) ^ (γ * l / 2) * (matrixOperatorNorm (a (T x) - a (T y)) /
          ((3 : ℝ) ^ (γ * l / 2) * vecNorm (x - y) ^ α)) =
          ν⁻¹ * matrixOperatorNorm (a (T x) - a (T y)) / vecNorm (x - y) ^ α := by
        field_simp
      rw [h3, div_le_iff₀ h2] at h1
      exact h1
  have hvs' : IsDivFormWeakSolutionOn (fun x ↦ 1 + b x) (cube (0 : Vec d) 1) v 0 := by
    have : (fun x ↦ (1 : Mat d) + b x) = fun x ↦ ν⁻¹ • (a (T x) - H) := funext hbT
    rw [this]; exact hvs
  have key := hlig α hα0 hα1 θ hθ0 b hskew hb0 hHold v hvs'
  have hS0 : MeasurableSet (cube (0 : Vec d) 0) := (compare_cube_domain 0 0).1.isOpen.measurableSet
  have hcz : cube z l = translateSet z ((3 : ℝ) ^ l • cube (0 : Vec d) 0) := by
    simpa using lipeu_cube_eq z 0 l
  have hczl : cube z l ⊆ cube 0 m := (compare_cube_mono z (show l ≤ l + 1 by omega)).trans hsub
  have hz1 : cube z (l + 1) = translateSet z ((3 : ℝ) ^ l • cube (0 : Vec d) 1) := by
    rw [add_comm l 1]; exact lipeu_cube_eq z 1 l
  have hfun : ∀ x, v.toFun x = ((3 : ℝ) ^ l)⁻¹ * u0.toFun ((3 : ℝ) ^ l • x + z) := hv
  have hL2 := lipeu_normalizedL2_affine hpos (cube (0 : Vec d) 1) z u1.toFun
  have hvfun : v.toFun = fun x ↦ ((3 : ℝ) ^ l)⁻¹ * u1.toFun ((3 : ℝ) ^ l • x + z) := funext hv
  have hL2' : normalizedL2On (cube (0 : Vec d) 1)
      (fun y ↦ v.toFun y - volumeAverage (cube (0 : Vec d) 1) v.toFun) =
      ((3 : ℝ) ^ l)⁻¹ * normalizedL2On (cube z (l + 1))
        (fun y ↦ u1.toFun y - volumeAverage (cube z (l + 1)) u1.toFun) := by
    rw [hvfun]
    have h := hL2
    rw [← hz1] at h
    exact h
  have hcong : ∀ᵐ x ∂volume.restrict (cube z (l + 1)), u1.toFun x =
      TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 x :=
    ae_restrict_of_ae_restrict_of_subset hsub hu0
  have hL2'' := liholder_osc_congr hcong
  have hgr : ∀ᵐ x ∂volume.restrict (cube z l), u1.grad x =
      solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 x :=
    ae_restrict_of_ae_restrict_of_subset (hczl) hg0
  have hk := lipeu_ae_affine hpos hS0 z key
  rw [← hcz] at hk
  filter_upwards [hk, hgr] with y hy hgy
  rw [hvg, hL2', hL2''] at hy
  have hy1 : (3 : ℝ) ^ l • ((3 : ℝ) ^ l)⁻¹ • (y - z) + z = y := by
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]; abel
  rw [hy1] at hy
  rw [← hgy]
  refine hy.trans (le_of_eq ?_)
  have e1 : C / α = 2 * C / γ := by rw [hα]; field_simp
  have e2 : 1 + (d : ℝ) / (2 * α) = 1 + (d : ℝ) / γ := by rw [hα]; field_simp
  have e3 : ((3 : ℝ) ^ l)⁻¹ = (3 : ℝ) ^ (-l) := (zpow_neg _ _).symm
  rw [e1, e2, e3]
  ring

end LagrangianIntermittency
