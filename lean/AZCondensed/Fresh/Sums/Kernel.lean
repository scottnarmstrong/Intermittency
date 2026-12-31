module

public import AZCondensed.Fresh.Real.Mollifier
public import AZCondensed.Prelim.AffineFit.ShellMoment
public import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderKernel
public import Algsuperdiff.Assumptions.ShellField.J2Observable
import AZCondensed.Prelim.Cubes.Geometry
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The integrable radial kernel estimate for a single shell -/

public section

open MeasureTheory Homogenization InnerProductSpace Set
open Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open AZCondensed.Fresh.RealMoment
open scoped Gradient InnerProductSpace Matrix.Norms.Elementwise ContDiff

namespace AZCondensed.Fresh.Sums

noncomputable section

variable {d : ℕ}

local instance (d : ℕ) : ContinuousENorm (ShellField.MatrixDerivative d) :=
  SeminormedAddGroup.toContinuousENorm

/-- The gradient of the column divergence of a shell, with row index the
gradient coordinate and column index the contracted matrix column. -/
@[expose] def shellGradDiv (j : ShellField d) (y : Vec d) : Mat d :=
  fun k l ↦ ∑ i : Fin d, (j.secondDeriv y (Pi.single k 1) (Pi.single i 1)) i l

private theorem continuous_shellGradDiv (j : ShellField d) : Continuous (shellGradDiv j) := by
  apply continuous_pi
  intro k
  apply continuous_pi
  intro l
  exact continuous_finsetSum _ fun i _ ↦
    (continuous_apply l).comp ((continuous_apply i).comp
      ((j.secondDeriv.continuous.clm_apply continuous_const).clm_apply continuous_const))

private theorem shellGradDiv_le_sup (γ : ℝ) (j : ShellField d) (x y : Vec d)
    (hy : y ∈ cube x 0) : ‖shellGradDiv j y‖ ≤ (d : ℝ) * Prelim.shellNormalizedSup γ 0 x 0 j := by
  let M := Prelim.shellNormalizedSup γ 0 x 0 j
  let F (z : Vec d) := matrixOperatorNorm (j z) +
    ShellField.matrixDerivativeNorm (j.deriv z) + ShellField.matrixSecondDerivativeNorm (j.secondDeriv z)
  have hc : Continuous F :=
    ((ShellField.continuous_matrixOperatorNorm.comp j.1.1.continuous).add
      (ShellField.matrixDerivativeNorm_continuous.comp j.deriv.continuous)).add
      (ShellField.matrixSecondDerivativeNorm_continuous.comp j.secondDeriv.continuous)
  have hM : M = ⨆ z : Metric.closedBall x (1 / 2), F z.1 := by
    unfold M Prelim.shellNormalizedSup
    rw [show (3 : ℝ) ^ (0 : ℤ) / 2 = 1 / 2 by norm_num]
    simp [F]
  have hb : BddAbove (Set.range (fun z : Metric.closedBall x (1 / 2) ↦ F z.1)) := by
    rw [← Set.image_eq_range]
    exact ((isCompact_closedBall x (1 / 2)).image hc).bddAbove
  have hy' : y ∈ Metric.closedBall x (1 / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    simpa [Real.norm_eq_abs] using (Prelim.mem_cube_iff_coord.1 hy i).le
  have hle : F y ≤ M := hM ▸ le_ciSup hb ⟨y, hy'⟩
  have hn := matrixOperatorNorm_nonneg (j y)
  have hn' := ShellField.matrixDerivativeNorm_nonneg (j.deriv y)
  have hH : ShellField.matrixSecondDerivativeNorm (j.secondDeriv y) ≤ M := by
    dsimp [F] at hle
    linarith only [hle, hn, hn']
  have hM₀ : 0 ≤ M := (ShellField.matrixSecondDerivativeNorm_nonneg _).trans hH
  refine (Matrix.norm_le_iff (by positivity)).2 ?_
  intro k l
  change |∑ i : Fin d, (j.secondDeriv y (Pi.single k 1) (Pi.single i 1)) i l| ≤ _
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have hunit (i : Fin d) : vecNorm (Pi.single i (1 : ℝ) : Vec d) ≤ 1 := by
    rw [vecNorm, PiLp.toLp_single, PiLp.norm_single]
    norm_num
  calc
    _ ≤ ∑ _i : Fin d, M := Finset.sum_le_sum fun i _ ↦
        (abs_entry_le_matrixOperatorNorm _ i l).trans
          ((ShellField.matrixOperatorNorm_apply_le_matrixDerivativeNorm _ _ (hunit i)).trans
            ((ShellField.matrixDerivativeNorm_apply_le_matrixSecondDerivativeNorm _ _ (hunit k)).trans hH))
    _ = _ := by simp [M]

private theorem shellSup_nonneg_zero (hd : 0 < d) (γ : ℝ) (j : ShellField d) (x : Vec d) :
    0 ≤ Prelim.shellNormalizedSup γ 0 x 0 j := by
  have hx : x ∈ cube x 0 := Prelim.mem_cube_iff_coord.2 (fun i ↦ by simp)
  have h := shellGradDiv_le_sup γ j x x hx
  exact nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h) (by exact_mod_cast hd)

private theorem operatorNorm_le_entrywise (A : Mat d) :
    matrixOperatorNorm A ≤ (d : ℝ) ^ 2 * ‖A‖ := by
  refine (matrixOperatorNorm_le_matrixFrobeniusNorm A).trans
    ((matrixFrobeniusNorm_le_sum_abs_entries A).trans ?_)
  calc
    _ ≤ ∑ _i : Fin d, ∑ _l : Fin d, ‖A‖ := Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun l _ ↦ by
        simpa only [Real.norm_eq_abs] using (Matrix.norm_entry_le_entrywise_sup_norm (i := i) (j := l) A)
    _ = _ := by simp [pow_two, mul_assoc]

private theorem support_in_ball {F : Type*} [TopologicalSpace F] [Zero F]
    (k : EuclideanSpace ℝ (Fin d) → F) (R : ℝ)
    (hk : ∀ z, R ≤ ‖z‖ → k z = 0) : HasCompactSupport k := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (lt_of_not_ge (fun h ↦ hz (hk z h))).le

private theorem scalar_kernel_convolution_bound
    (hd : 0 < d) (γ : ℝ) (j : ShellField d) (x : Vec d) {r : ℝ}
    (hball : ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ < r / 8 → x - WithLp.ofLp z ∈ cube x 0)
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (hc : Continuous K)
    (hs : ∀ z, r / 8 ≤ ‖z‖ → K z = 0) :
    Integrable (fun z ↦ K z • shellGradDiv j (x - WithLp.ofLp z)) ∧
      matrixOperatorNorm (∫ z, K z • shellGradDiv j (x - WithLp.ofLp z)) ≤
      (d : ℝ) ^ 3 * (∫ z, |K z|) * Prelim.shellNormalizedSup γ 0 x 0 j := by
  let M := Prelim.shellNormalizedSup γ 0 x 0 j
  have hM : 0 ≤ M := shellSup_nonneg_zero hd γ j x
  have hKi : Integrable K := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (r / 8)) (by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (lt_of_not_ge (fun h ↦ hz (hs z h))).le))
  have hpt (z : EuclideanSpace ℝ (Fin d)) :
      ‖K z • shellGradDiv j (x - WithLp.ofLp z)‖ ≤ |K z| * ((d : ℝ) * M) := by
    rw [norm_smul, Real.norm_eq_abs]
    by_cases hz : ‖z‖ < r / 8
    · exact mul_le_mul_of_nonneg_left (shellGradDiv_le_sup γ j x _ (hball z hz)) (abs_nonneg _)
    · rw [hs z (le_of_not_gt hz), abs_zero, zero_mul, zero_mul]
  have hi : Integrable (fun z ↦ |K z| * ((d : ℝ) * M)) := hKi.abs.mul_const _
  refine ⟨(hc.smul ((continuous_shellGradDiv j).comp
    (continuous_const.sub (PiLp.continuous_ofLp 2 _)))).integrable_of_hasCompactSupport
      (support_in_ball _ (r / 8) fun z hz ↦ by
        change K z • shellGradDiv j (x - WithLp.ofLp z) = 0
        rw [hs z hz, zero_smul]), ?_⟩
  have hn := norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall hpt)
  rw [integral_mul_const] at hn
  calc
    _ ≤ (d : ℝ) ^ 2 * ‖∫ z, K z • shellGradDiv j (x - WithLp.ofLp z)‖ := operatorNorm_le_entrywise _
    _ ≤ (d : ℝ) ^ 2 * ((∫ z, |K z|) * ((d : ℝ) * M)) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by ring

private theorem integral_norm_dilate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : EuclideanSpace ℝ (Fin d) → E) {r : ℝ} (hr : 0 < r) :
    (∫ z, ‖r ^ (-(d : ℤ)) • k (r⁻¹ • z)‖) = ∫ z, ‖k z‖ := by
  simp_rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ r ^ (-(d : ℤ)))]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume (fun z ↦ ‖k z‖) hr.le,
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, zpow_neg, zpow_natCast,
    inv_mul_cancel₀ (by positivity), one_mul]

private theorem primitive_gradient_dilate (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hψ : ∀ z, HasGradientAt (radialMollifierPrimitive φ) (-φ z • z) z)
    (r : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ∇ (mollifierDilate (radialMollifierPrimitive φ) r) z =
      (r ^ (-(d : ℤ)) * r⁻¹) • (-φ (r⁻¹ • z) • (r⁻¹ • z)) := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := ((hψ (r⁻¹ • z)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).const_smul r⁻¹)).const_mul (r ^ (-(d : ℤ)))
  refine h.congr_fderiv ?_
  ext v
  simp [toDual_apply_apply]
  ring

private theorem gradient_kernel_convolution_bound
    (hd : 0 < d) (γ : ℝ) (j : ShellField d) (x : Vec d) {r : ℝ}
    (hball : ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ < r / 8 → x - WithLp.ofLp z ∈ cube x 0)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hGc : Continuous G)
    (hGz : ∀ z, r / 8 ≤ ‖z‖ → G z = 0) :
    let B := fun z : EuclideanSpace ℝ (Fin d) ↦ shellGradDiv j (x - WithLp.ofLp z)
    let E : Vec d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap
    let D : EuclideanSpace ℝ (Fin d) → ShellField.MatrixDerivative d :=
      fun z ↦ ((innerSL ℝ (G z)).comp E).smulRight (B z)
    Integrable D ∧ ShellField.matrixDerivativeNorm (∫ z, D z) ≤
      (d : ℝ) ^ 3 * (∫ z, ‖G z‖) * Prelim.shellNormalizedSup γ 0 x 0 j := by
  intro B E D
  let M := Prelim.shellNormalizedSup γ 0 x 0 j
  have hM : 0 ≤ M := shellSup_nonneg_zero hd γ j x
  have hBc : Continuous B := (continuous_shellGradDiv j).comp
    (continuous_const.sub (PiLp.continuous_ofLp 2 _))
  have hDc : Continuous D := by
    have hc := (ContinuousLinearMap.smulRightL ℝ (Vec d) (Mat d)).continuous₂.comp
      ((((innerSL ℝ).continuous.comp hGc).clm_comp_const E).prodMk hBc)
    exact hc
  have hDi : Integrable D := hDc.integrable_of_hasCompactSupport (support_in_ball D (r / 8) fun z hz ↦ by
    dsimp [D]
    rw [hGz z hz]
    simp)
  have hGi : Integrable G := hGc.integrable_of_hasCompactSupport (support_in_ball G (r / 8) hGz)
  refine ⟨hDi, ?_⟩
  apply csSup_le (show (ShellField.matrixDerivativeNormValueSet (∫ z, D z)).Nonempty from ⟨0, none, rfl⟩)
  rintro a ⟨u, rfl⟩
  cases u with
  | none => change 0 ≤ _; positivity
  | some v =>
    let K := fun z ↦ ⟪G z, WithLp.toLp 2 v.1⟫_ℝ
    have hKc : Continuous K := hGc.inner continuous_const
    have hKz (z : EuclideanSpace ℝ (Fin d)) (hz : r / 8 ≤ ‖z‖) : K z = 0 := by
      change ⟪G z, WithLp.toLp 2 v.1⟫_ℝ = 0
      rw [hGz z hz, inner_zero_left]
    have hKabs (z : EuclideanSpace ℝ (Fin d)) : |K z| ≤ ‖G z‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) v.2)
    have hKle : (∫ z, |K z|) ≤ ∫ z, ‖G z‖ :=
      integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) hGi.norm (.of_forall hKabs)
    change matrixOperatorNorm ((∫ z, D z) v.1) ≤ _
    have hEq := (ContinuousLinearMap.apply ℝ (Mat d) v.1).integral_comp_comm hDi
    change (∫ z, D z v.1) = (∫ z, D z) v.1 at hEq
    rw [← hEq]
    have hD (z : EuclideanSpace ℝ (Fin d)) : D z v.1 = K z • B z := by
      simp [D, K, E, innerSL_apply_apply]
    simp_rw [hD]
    exact (scalar_kernel_convolution_bound hd γ j x hball K hKc hKz).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKle (by positivity)) hM)

/-- Equation (4.17). For the fixed dimension-dependent radial mollifier (the ABK unit-mass kernel at
scale 1/16), convolution of the auxiliary kernel and its spatial gradient against the gradient of
the shell divergence is bounded at the two orders by the normalized shell supremum. The bounds use
the Euclidean induced matrix and derivative norms. -/
theorem radial_kernel_convolution_bound (d : ℕ) (hd : 0 < d) :
    let φ := radialKernelScaled d (1 / 16)
    let ψ := radialMollifierPrimitive φ
    ∃ C : ℝ, 0 < C ∧ ∀ (γ : ℝ) (j : ShellField d) (r : ℝ), 0 < r → r ≤ 1 →
      ∀ x : Vec d,
      let P := mollifierDilate ψ r
      let B := fun z : EuclideanSpace ℝ (Fin d) ↦ shellGradDiv j (x - WithLp.ofLp z)
      let E : Vec d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap
      let D : EuclideanSpace ℝ (Fin d) → ShellField.MatrixDerivative d :=
        fun z ↦ ((innerSL ℝ (∇ P z)).comp E).smulRight (B z)
      let M := Prelim.shellNormalizedSup γ 0 x 0 j
      Integrable P ∧ Integrable (∇ P) ∧ Integrable (fun z ↦ P z • B z) ∧ Integrable D ∧
        r * matrixOperatorNorm (∫ z, P z • B z) ≤ (d : ℝ) ^ 3 * r * (∫ z, |P z|) * M ∧
        r * matrixOperatorNorm (∫ z, P z • B z) ≤ C * r * M ∧
        r * ShellField.matrixDerivativeNorm (∫ z, D z) ≤ (d : ℝ) ^ 3 * r * (∫ z, ‖∇ P z‖) * M ∧
        r * ShellField.matrixDerivativeNorm (∫ z, D z) ≤ C * M := by
  intro φ ψ
  have hp : ContDiff ℝ ∞ φ := radialKernelScaled_contDiff d
  have hs : tsupport φ ⊆ Metric.ball 0 (1 / 8) :=
    (tsupport_radialKernelScaled_subset d (by norm_num : (0 : ℝ) < 1 / 16)).trans
      (Metric.closedBall_subset_ball (by norm_num))
  have hz : ∀ z y, ‖z‖ = ‖y‖ → φ z = φ y := fun _ _ h ↦ radialKernelScaled_radial d h
  have hm : ∫ z, φ z = 1 := radialKernelScaled_integral_eq_one d (by norm_num)
  have hψ := (radial_mollifier_differentiation hd φ hp hs hz hm).1
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun z ↦ (hψ z).hasFDerivAt.continuousAt
  have hφzero (z : EuclideanSpace ℝ (Fin d)) (h : 1 / 8 ≤ ‖z‖) : φ z = 0 := by
    by_contra hn
    have := hs (subset_tsupport φ hn)
    rw [Metric.mem_ball, dist_zero_right] at this
    exact (not_lt_of_ge h) this
  have hψzero (z : EuclideanSpace ℝ (Fin d)) (h : 1 / 8 ≤ ‖z‖) : ψ z = 0 := by
    let i : Fin d := ⟨0, hd⟩
    have he : ‖(WithLp.toLp 2 (firstCoordVec d) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
      have heq : firstCoordVec d = Pi.single i 1 := by
        ext k
        simp [firstCoordVec, Pi.single_apply, Fin.ext_iff, i]
      rw [heq, PiLp.toLp_single, PiLp.norm_single]
      norm_num
    unfold ψ radialMollifierPrimitive
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0) ?_, integral_zero]
    intro t ht
    have ht' : 0 < t := (by linarith : 0 < ‖z‖).trans ht
    change t * φ (t • WithLp.toLp 2 (firstCoordVec d)) = 0
    have htφ : 1 / 8 ≤ ‖t • (WithLp.toLp 2 (firstCoordVec d) : EuclideanSpace ℝ (Fin d))‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht', he, mul_one]
      exact h.trans ht.le
    rw [hφzero _ htφ, mul_zero]
  let gψ := fun z : EuclideanSpace ℝ (Fin d) ↦ -φ z • z
  let I₀ := ∫ z, |ψ z|
  let I₁ := ∫ z, ‖gψ z‖
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun _ ↦ abs_nonneg _
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun _ ↦ norm_nonneg _
  let C := (d : ℝ) ^ 3 * (1 + I₀ + I₁)
  have hC₀ : (d : ℝ) ^ 3 * I₀ ≤ C := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hC₁ : (d : ℝ) ^ 3 * I₁ ≤ C := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro γ j r hr hr₁ x P B E D M
  have hM : 0 ≤ M := shellSup_nonneg_zero hd γ j x
  have hball (z : EuclideanSpace ℝ (Fin d)) (h : ‖z‖ < r / 8) :
      x - WithLp.ofLp z ∈ cube x 0 := by
    refine Prelim.mem_cube_iff_coord.2 fun i ↦ ?_
    simp only [Pi.sub_apply, sub_sub_cancel_left, abs_neg, zpow_zero, mul_one]
    exact (PiLp.norm_apply_le z i).trans_lt (by linarith)
  have hscale (z : EuclideanSpace ℝ (Fin d)) (h : r / 8 ≤ ‖z‖) : 1 / 8 ≤ ‖r⁻¹ • z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_eq_div, le_div_iff₀ hr]
    linarith
  have hPz (z : EuclideanSpace ℝ (Fin d)) (h : r / 8 ≤ ‖z‖) : P z = 0 := by
    simp [P, mollifierDilate, hψzero _ (hscale z h)]
  have hgrad (z : EuclideanSpace ℝ (Fin d)) : ∇ P z =
      (r ^ (-(d : ℤ)) * r⁻¹) • gψ (r⁻¹ • z) := primitive_gradient_dilate φ hψ r z
  have hGz (z : EuclideanSpace ℝ (Fin d)) (h : r / 8 ≤ ‖z‖) : ∇ P z = 0 := by
    rw [hgrad]
    simp [gψ, hφzero _ (hscale z h)]
  have hPc : Continuous P := continuous_const.mul (hψc.comp (continuous_id.const_smul r⁻¹))
  have hGc : Continuous (∇ P) := by
    rw [show (∇ P) = fun z ↦ (r ^ (-(d : ℤ)) * r⁻¹) • gψ (r⁻¹ • z) from funext hgrad]
    fun_prop (disch := exact hp.continuous)
  have hIPr : ∫ z, |P z| = I₀ := by
    simpa only [P, mollifierDilate, Real.norm_eq_abs, smul_eq_mul] using
      integral_norm_dilate ψ hr
  have hIGr : ∫ z, ‖∇ P z‖ = r⁻¹ * I₁ := by
    simp_rw [hgrad, mul_comm (r ^ (-(d : ℤ))) r⁻¹, mul_smul, norm_smul r⁻¹,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    rw [integral_const_mul, integral_norm_dilate gψ hr]
  obtain ⟨hPi, h₀⟩ := scalar_kernel_convolution_bound hd γ j x hball P hPc hPz
  obtain ⟨hDi, h₁⟩ := gradient_kernel_convolution_bound hd γ j x hball (∇ P) hGc hGz
  refine ⟨hPc.integrable_of_hasCompactSupport (support_in_ball P (r / 8) hPz),
    hGc.integrable_of_hasCompactSupport (support_in_ball (∇ P) (r / 8) hGz), hPi, hDi, ?_, ?_, ?_, ?_⟩
  · calc
      _ ≤ r * ((d : ℝ) ^ 3 * (∫ z, |P z|) * M) := mul_le_mul_of_nonneg_left h₀ hr.le
      _ = _ := by ring
  · rw [hIPr] at h₀
    calc
      _ ≤ r * ((d : ℝ) ^ 3 * I₀ * M) := mul_le_mul_of_nonneg_left h₀ hr.le
      _ = ((d : ℝ) ^ 3 * I₀) * r * M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₀ hr.le) hM
  · calc
      _ ≤ r * ((d : ℝ) ^ 3 * (∫ z, ‖∇ P z‖) * M) := mul_le_mul_of_nonneg_left h₁ hr.le
      _ = _ := by ring
  · rw [hIGr] at h₁
    calc
      _ ≤ r * ((d : ℝ) ^ 3 * (r⁻¹ * I₁) * M) := mul_le_mul_of_nonneg_left h₁ hr.le
      _ = ((d : ℝ) ^ 3 * I₁) * M := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₁ hM

end

end AZCondensed.Fresh.Sums
