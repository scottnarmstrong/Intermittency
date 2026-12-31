module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.cubeError
public import ScalarMultifractal.Dimension.Local.Setting.Objects
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Prelim.Perturb.SmoothSmall
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Root.ExpA.Far
import AnomalousScaling.Root.Near.Cutoff
import AnomalousScaling.Root.Moments.Centre
import ScalarMultifractal.Thin.Block.Shells

/-! # The error with the cutoff `0` and the error with a lower cutoff (Section 9.2)

Source: `sections/09-thin.tex:80`. The source has, for a cube `T` of scale `j ≤ r + 2` contained in `W_I`,
`e(T; 0)² ≤ (2 + C γ^{3/8}) e(T; r + 2)² + C γ^{3/4}` if `Z⁺_I ≤ γ^{-1/8}`. Here only the consequence used later is
proved: a small error with the cutoff `r + 2` gives a small error with the cutoff `0`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.TwoLevel IntermittentField ScalarMultifractal.Dimension.Local
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.Thin.Block

variable {d : ℕ}

/-- The centring of `a_0` on `T` is that of `a_m` plus the average of `k_0 - k_m`. -/
private theorem rootCutoffShift_add (ν : ℝ) (y : Vec d) {j m : ℤ} (hj : j ≤ m) (hm : m ≤ 0)
    (ω : ℤ → ShellField d) :
    Root.rootCutoffShift ν 1 y j 0 ω = Root.rootCutoffShift ν 1 y j m ω +
      volumeAverageMat (cube y j) (shellBand ω m 0) := by
  have hD := cube_isDomain y j
  rw [Root.rootCutoffShift, Root.rootCutoffShift, ite_eq_left (hj.trans hm), ite_eq_left hj,
    compare_rotCube_one]
  ext a b
  have hc (f : Vec d → Mat d) (hf : Continuous f) :
      IntegrableOn (fun z ↦ f z a b) (cube y j) :=
    ((((continuous_apply b).comp (continuous_apply a)).comp hf).continuousOn.integrableOn_compact
      hD.2.1.isCompact_closure).mono_set subset_closure
  have h₁ := hc (fun z ↦ coeffField ν m ω z - coeffField ν j ω z)
    ((continuous_coeffField ν m ω).sub (continuous_coeffField ν j ω))
  have h₂ := hc (shellBand ω m 0) (contDiff_band ω m 0).continuous
  simp only [volumeAverageMat, volumeAverage, Matrix.add_apply]
  rw [← mul_add, ← integral_add h₁ h₂]
  refine congrArg (_ * ·) (integral_congr_ae (.of_forall fun z ↦ ?_))
  have := congrFun (congrFun (coeffField_eq_add_shellBand ν ω m 0 z) a) b
  simp only [Matrix.sub_apply, Matrix.add_apply] at this ⊢
  rw [this]
  ring

/-- **The error test with the cutoff `0`.** For `t ≤ 1` there is `γ₀`, depending on `d`, `c_*` and `t`,
such that for `γ ≤ γ₀`: if `e(y + □_j; m) ≤ t/4` with `j ≤ m = r + 2 ≤ 0`, `y + □_j ⊆ W_I`,
`I = x + □_r`, and `Z⁺_I ≤ γ^{-1/8}`, then `e(y + □_j; 0) ≤ t`. -/
theorem exists_cubeError_zero_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 1) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (x y : Vec d) (r j : ℤ) (ω : ℤ → ShellField d), r + 2 ≤ 0 → j ≤ r + 2 →
        cube y j ⊆ cube x (r + 2) → upperShellSize γ x r ω ≤ γ ^ (-(1 / 8) : ℝ) →
        cubeError M (r + 2) y j (1 / 32) ω ≤ t / 4 → cubeError M 0 y j (1 / 32) ω ≤ t := by
  obtain ⟨C, hC, hpert⟩ := homogErrorS_add_smooth_skew_sq_le (d := d) hd
  obtain ⟨_, _, hdiff⟩ := Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨γ₁, hγ₁, hdiff⟩ := hdiff cstar hc
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  set A := 3 / 2 * cstar ^ (-(1 / 2 : ℝ)) with hA
  have hA0 : 0 < A := by positivity
  -- the smallness of the size of the field
  set ρ := t / (4 * C * (A + 1)) with hρ
  have hρ0 : 0 < ρ := div_pos ht.1 (by positivity)
  refine ⟨min (min γ₁ 1) (ρ ^ 4), lt_min (lt_min hγ₁.1 one_pos) (by positivity), ?_⟩
  intro γ M hM hγ x y r j ω hr hj hsub hZ he
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hγ1 : γ ≤ 1 := hγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hσ : 0 < sigmaBar M j := (Annealed.sigmaBar M j).2
  have hD := cube_isDomain y j
  set K := shellBand ω (r + 2) 0 with hK
  have hKs : IsSkewW2Infty (rotCube 1 y j) K := by
    have h : K = fun z ↦ coeffField M.nu 0 ω z - coeffField M.nu (r + 2) ω z := funext fun z ↦ by
      rw [coeffField_eq_add_shellBand M.nu ω (r + 2) 0 z, add_sub_cancel_left]
    rw [compare_rotCube_one, h]
    exact Root.rootNear_isSkewW2Infty M.nu 0 (r + 2) ω (compare_cube_domain y j).1.convex hD.2.1
  set B := (skewSize (sigmaBar M j) j (cube y j) K).toReal with hB
  -- the size of the field on `T`
  have hBle : B ≤ A * ρ := by
    obtain ⟨hfin, -⟩ := ofReal_upperShellSize γ x hr ω
    set Z := skewSize ((3 : ℝ) ^ (γ * ((r + 2 : ℤ) : ℝ))) (r + 2) (cube x (r + 2)) K with hZdef
    have h3 : (0 : ℝ) < (3 : ℝ) ^ (γ * j) := by positivity
    have h₁ : skewSize ((3 : ℝ) ^ (γ * j)) j (cube y j) K ≤ Z := by
      refine (skewSize_descend_le (γ := γ) hj hsub K).trans (mul_le_of_le_one_left' ?_)
      refine ENNReal.ofReal_le_one.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_)
      have := mul_nonneg (sub_nonneg.2 hγ1) (sub_nonneg.2 (Int.cast_le.2 hj : (j : ℝ) ≤ _))
      linarith only [this]
    have h₂ : skewSize (sigmaBar M j) j (cube y j) K =
        ENNReal.ofReal ((sigmaBar M j)⁻¹ * (3 : ℝ) ^ (γ * j)) *
          skewSize ((3 : ℝ) ^ (γ * j)) j (cube y j) K := by
      unfold skewSize
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc, mul_inv_cancel₀ h3.ne',
        mul_one]
    have h₄ : B ≤ (sigmaBar M j)⁻¹ * (3 : ℝ) ^ (γ * j) * Z.toReal := by
      rw [hB, h₂, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin h₁) (by positivity)
    have h₅ : Z.toReal ≤ γ ^ (-(1 / 8) : ℝ) := by
      refine le_trans ?_ hZ
      have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ (3 / 2 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast (by lia : 1 ≤ d)) (by norm_num)
      exact le_mul_of_one_le_left ENNReal.toReal_nonneg hd1
    have h₆ := ((hdiff γ M hM).2 (hγ.trans ((min_le_left _ _).trans (min_le_left _ _))) j j
      le_rfl).2.2
    have h₇ : Real.sqrt γ * γ ^ (-(1 / 8) : ℝ) ≤ ρ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hγ0]
      refine (Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1 (by norm_num : (1 / 4 : ℝ) ≤ _)).trans ?_
      refine (Real.rpow_le_rpow hγ0.le (hγ.trans (min_le_right _ _)) (by norm_num)).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
      norm_num
    calc B ≤ A * Real.sqrt γ * γ ^ (-(1 / 8) : ℝ) :=
          h₄.trans (mul_le_mul h₆ h₅ ENNReal.toReal_nonneg (by positivity))
      _ ≤ A * ρ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₇ hA0.le
  have hCB : C * B ≤ t / 4 := by
    refine (mul_le_mul_of_nonneg_left hBle hC0.le).trans ?_
    rw [hρ, mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have := mul_nonneg hC0.le ht.1.le
    linarith only [this]
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hBC : B ≤ C⁻¹ := by
    rw [← one_div, le_div_iff₀' hC0]
    linarith only [hCB, ht.2]
  -- the field with the cutoff `r + 2`, centred on `T`
  set a : CoeffField d := fun z ↦ coeffField M.nu (r + 2) ω z -
    Root.rootCutoffShift M.nu 1 y j (r + 2) ω with ha
  have haE : IsUniformlyElliptic (rotCube 1 y j) a :=
    Root.rootAdjusted_elliptic M.nu_pos (R := 1) (one_mem _) y j (r + 2) ω
  have hvol : 0 < (volume (cube y j)).toReal :=
    ENNReal.toReal_pos (hD.1.measure_ne_zero volume hD.2.2) hD.2.1.measure_lt_top.ne
  have h := hpert (one_mem _) (x := y) (l := j) (G := cube y j) hD.1.measurableSet hvol
    (by rw [compare_rotCube_one]) haE hKs (σ := sigmaBar M j) (s := 1 / 32) (δ := 1) hσ
    (by norm_num) (by norm_num) one_pos le_rfl (he.trans (by linarith only [ht.2]))
    (by rw [compare_rotCube_one]; exact hBC)
  rw [compare_rotCube_one] at h
  have heq : (fun z ↦ a z + (K z - volumeAverageMat (cube y j) K)) = fun z ↦
      coeffField M.nu 0 ω z - Root.rootCutoffShift M.nu 1 y j 0 ω := by
    funext z
    rw [ha, rootCutoffShift_add M.nu y hj hr ω, coeffField_eq_add_shellBand M.nu ω (r + 2) 0 z]
    dsimp only
    abel
  rw [heq] at h
  change cubeError M 0 y j (1 / 32) ω ^ 2 ≤
    (1 + 1 + C * B) * cubeError M (r + 2) y j (1 / 32) ω ^ 2 + C * 1⁻¹ * B ^ 2 at h
  have he0 : 0 ≤ cubeError M (r + 2) y j (1 / 32) ω := homogErrorS_nonneg (by norm_num) _ _ _ _ _
  have h₁ := pow_le_pow_left₀ he0 he 2
  have h₂ : (1 + 1 + C * B) * cubeError M (r + 2) y j (1 / 32) ω ^ 2 ≤ 3 * (t / 4) ^ 2 :=
    mul_le_mul (by linarith only [hCB, ht.2]) h₁ (sq_nonneg _) (by norm_num)
  have h₃ : C * 1⁻¹ * B ^ 2 ≤ (t / 4) ^ 2 := by
    have h₄ : B ≤ C * B := le_mul_of_one_le_left hB0 hC
    calc C * 1⁻¹ * B ^ 2 = C * B * B := by ring
      _ ≤ t / 4 * (t / 4) := mul_le_mul hCB (h₄.trans hCB) hB0 (by linarith only [ht.1])
      _ = _ := by ring
  refine le_of_pow_le_pow_left₀ two_ne_zero ht.1.le (h.trans ?_)
  have := sq_nonneg t
  linarith only [h₂, h₃, this]

end ScalarMultifractal.Thin.Block
