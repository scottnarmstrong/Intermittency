module

public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Prelim.Defs.Weighted
public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import IntermittentField.Frozen.Defs.cubeError
import AnomalousScaling.FirstOrder.Defs.Displays
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Root.ExpA.Far
import AnomalousScaling.TwoLevel.A2.ParentReadout
import AnomalousScaling.TwoLevel.C.Remainders
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Exponents.Joining.Chain.Event
import IntermittentField.Exponents.Projections.Coefficients
import IntermittentField.Exponents.Projections.Perturbation
import ScalarMultifractal.Dimension.Local.Energy.Remainder
import ScalarMultifractal.Dimension.Local.Oscillation
import ScalarMultifractal.Dimension.Local.Setting.GoodScale

/-! # The one-window comparison (Section 14.1, Step 1)

Source: `sections/14b-one.tex:20-38`. On a window `W = x + □_w` where the error `e(W; w)` and the
size of the shells above the scale `w` are at most `η`, the gradient of a solution `u` with the full
field `a_0` is compared, on the central ninth of `W`, with that of the solution `F(W, ζ, 0; a_w)`.
The intermediate function is `F⁺ = F(W, ζ, 0; a_0)`. The paper bounds the energy of `F⁺ - F` on all
of `W`; here the interior bound of Lemma 5.3, Step 3, is used, which is enough. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.TwoLevel IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.One.Blocks

variable {d : ℕ}

/-- The solution `F(W, ζ, 0; a_m)` on `W = x + □_r` with `e(W; m) ≤ 1`: its energy is at most
`9 σ̄_r |ζ|²` and its distance to `y ↦ ζ · y` is at most `C e(W; m) |ζ|`. -/
private theorem exists_affine_solution_bounds (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (x : Vec d) (r m : ℤ),
      cubeError M m x r (1 / 32) ω ≤ 1 → ∀ ζ : Vec d,
      ∃ F : H1Function (cube x r),
        IsDivFormWeakSolutionOn (coeffField M.nu m ω).toFun (cube x r) F 0 ∧
        F.grad =ᵐ[volume.restrict (cube x r)] solutionGrad (cube x r) (cube_isDomain x r)
          (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain x r).2.1) ζ 0 ∧
        MemLp (fun y ↦ F.toFun y - vecDot ζ y) 2 (volume.restrict (cube x r)) ∧
        cubeOscillation (cube x r) r (fun y ↦ F.toFun y - vecDot ζ y) ≤
          C * cubeError M m x r (1 / 32) ω * vecNorm ζ ∧
        volumeAverage (cube x r) (fun y ↦ M.nu * vecNormSq (F.grad y)) ≤
          9 * sigmaBar M r * vecNorm ζ ^ 2 := by
  obtain ⟨C, hC, H⟩ := FirstOrder.osa_oscillation_affine d hd
  refine ⟨3 * C, by positivity, fun M ω x r m he ζ ↦ ?_⟩
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain x r).2.1
  have hσ : 0 < sigmaBar M r := (Annealed.sigmaBar M r).2
  have hs : ∀ᵐ p ∂volume.restrict (cube x r),
      symmPart (coeffField M.nu m ω p) = M.nu • (1 : Mat d) := .of_forall fun p ↦
    FirstOrder.osa_symmPart_coeffField M.nu m ω p
  obtain ⟨F, -, hFg, hF, hbc⟩ := exists_twoLevel_affine_h1 (compare_cube_domain x r).1
    (cube_isDomain x r) (coeffField M.nu m ω) ha ζ
  obtain ⟨hmem, hosc⟩ := H x r _ ha M.nu M.nu_pos hs _ hσ ζ F hF hbc
  have h₂ := FirstOrder.fo_affine ha M.nu_pos.le hs hσ (s := 1 / 2) (by norm_num) ζ F hF hbc
  rw [show (1 / 2 : ℝ) / 8 = 1 / 16 by norm_num] at h₂
  have hε : FirstOrder.foError (1 / 16) (sigmaBar M r) x r (coeffField M.nu m ω) ≤
      cubeError M m x r (1 / 32) ω :=
    (FirstOrder.foError_le (by norm_num) _ x r _
      (Root.rootCutoffShift_isSkew M.nu 1 x r m ω)).trans
      (homogErrorS_antitone (by norm_num) (by norm_num) 1 x r _ _)
  have hen₀ := FirstOrder.foEnergy_nonneg (sigmaBar M r) M.nu (cube x r) F.grad
  have hen : FirstOrder.foEnergy (sigmaBar M r) M.nu (cube x r) F.grad ≤ 3 * vecNorm ζ :=
    h₂.trans (mul_le_mul_of_nonneg_right (by linarith only [hε, he]) (vecNorm_nonneg _))
  refine ⟨F, hF, hFg, hmem, hosc.trans ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left (mul_le_mul hε hen hen₀
      ((FirstOrder.foError_nonneg (by norm_num) _ _ _ _).trans hε)) hC.le
    linarith only [h]
  · have h := pow_le_pow_left₀ hen₀ hen 2
    rw [FirstOrder.foEnergy, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hσ.le, Real.sq_sqrt M.nu_pos.le,
      normalizedL2On, Real.sq_sqrt (volumeAverage_sq_nonneg _ _), inv_mul_le_iff₀ hσ] at h
    simp only [vecNorm_sq_eq_vecNormSq] at h
    have hsm := volumeAverage_smul (cube x r) M.nu fun y ↦ vecNormSq (F.grad y)
    refine (hsm.trans_le h).trans_eq ?_
    rw [mul_pow, vecNorm_sq_eq_vecNormSq]
    ring

/-- **(e.one0.window), the one-window comparison.** There are `η₀ ∈ (0, 1/2]` and `C_W`, depending on
`d` only, such that for `η ≤ η₀`, a window `W = x + □_w`, `w ≤ 0`, with `e(W; w) ≤ η` and
`σ̄_w⁻¹ (3^w ‖∇q‖ + 3^{2w} ‖∇²q‖) ≤ η` on `W`, `q = k_0 - k_w`, every solution `u ∈ H¹(W)` of
`-∇·a_0∇u = 0` and every affine function `ℓ` with slope `ζ`,
`(ν/σ̄_w) ⨍_{x+□_{w-2}} |∇u - ∇F(W, ζ, 0; a_w)|² ≤ C_W (3^{-w} ‖u - ℓ‖_{L²(W)} + η |ζ|)²`. -/
theorem exists_window_comparison (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ η₀ CW : ℝ, η₀ ∈ Set.Ioc 0 (1 / 2) ∧ 0 < CW ∧
      ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (x : Vec d) (w : ℤ), w ≤ 0 →
      ∀ η ∈ Set.Ioc 0 η₀, cubeError M w x w (1 / 32) ω ≤ η →
        skewSize (sigmaBar M w) w (cube x w) (shellBand ω w 0) ≤ ENNReal.ofReal η →
      ∀ u : H1Function (cube x w),
        IsDivFormWeakSolutionOn (coeffField M.nu 0 ω).toFun (cube x w) u 0 →
      ∀ (c : ℝ) (ζ : Vec d),
        (sigmaBar M w)⁻¹ * volumeAverage (cube x (w - 2)) (fun y ↦ M.nu * vecNormSq (u.grad y -
          solutionGrad (cube x w) (cube_isDomain x w) (coeffField M.nu w ω)
            (coeffField_isUniformlyElliptic M.nu_pos w ω (cube_isDomain x w).2.1) ζ 0 y)) ≤
        CW * ((3 : ℝ) ^ (-w) * normalizedL2On (cube x w) (fun y ↦ u.toFun y - affineEval c ζ y) +
          η * vecNorm ζ) ^ 2 := by
  obtain ⟨C₁, hC₁, H₁⟩ := exproj_centered_error_le d hd (Real.sqrt d)
  obtain ⟨C₂, hC₂, H₂⟩ := exproj_cacc (d := d)
  obtain ⟨C₃, hC₃, H₃⟩ := exists_affine_solution_bounds d hd
  obtain ⟨C₄, hC₄, H₄⟩ := Dimension.Local.exists_remainder_energy_le d
  refine ⟨min (1 / 2) (8 * C₁)⁻¹, 32 * C₂ * (1 + 8 * C₁ * C₃) ^ 2 +
    2 * C₄ * ((C₃ * (8 * C₁ + 1)) ^ 2 + 9 * (d : ℝ) ^ 3), ⟨by positivity, min_le_left _ _⟩,
    by positivity, ?_⟩
  intro M ω x w hw η hη he hsize u hu c ζ
  obtain ⟨l, rfl⟩ : ∃ l, w = l + 2 := ⟨w - 2, (sub_add_cancel w 2).symm⟩
  rw [add_sub_cancel_right]
  have hη₀ := hη.1.le
  have hη₁ : η ≤ 1 / 2 := hη.2.trans (min_le_left _ _)
  have hη₂ : 8 * C₁ * η ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (hη.2.trans (min_le_right _ _))
      (by positivity : 0 ≤ 8 * C₁)
    rwa [mul_inv_cancel₀ (by positivity)] at h
  have hσ : 0 < sigmaBar M (l + 2) := (Annealed.sigmaBar M (l + 2)).2
  obtain ⟨hdom, -, hfin, hvol⟩ := compare_cube_domain x (l + 2)
  have hvol₀ : (volume (cube x (l + 2))).toReal ≠ 0 := by rw [hvol]; positivity
  have ha := coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain x (l + 2)).2.1
  have hB : (skewSize (sigmaBar M (l + 2)) (l + 2) (cube x (l + 2)) (shellBand ω (l + 2) 0)).toReal ≤
      η := ENNReal.toReal_le_of_le_ofReal hη₀ hsize
  -- the error at the full cutoff
  have he₀ : cubeError M 0 x (l + 2) (1 / 32) ω ≤ 8 * C₁ * η := by
    have hsub : rotCube 1 x (l + 2) ⊆ cube x (l + 2) := (compare_rotCube_one x (l + 2)).subset
    obtain ⟨-, h⟩ := H₁ (i := l + 2) (m := 0) hdom.isOpen hdom.isBoundedDomain.isBounded hdom.convex
      (fun y hy z hz ↦ vecNorm_sub_le_of_mem_cube x _ hy hz) hsub hsub M.nu_pos hσ ω
    have hE : homogErrorS (1 / 32) 1 x (l + 2) (coeffField M.nu (l + 2) ω).toFun
        (sigmaBar M (l + 2)) ≤ η := (Dimension.Local.cubeError_self M x (l + 2) _ ω).symm.trans_le he
    have hE₀ : 0 ≤ homogErrorS (1 / 32) 1 x (l + 2) (coeffField M.nu (l + 2) ω).toFun
        (sigmaBar M (l + 2)) := homogErrorS_nonneg (by norm_num) ..
    have hB₀ := ENNReal.toReal_nonneg (a := skewSize (sigmaBar M (l + 2)) (l + 2) (cube x (l + 2))
      (shellBand ω (l + 2) 0))
    have hK : volumeAverageMat (rotCube 1 x (l + 2)) (shellBand ω (l + 2) 0) =
        Root.rootCutoffShift M.nu 1 x (l + 2) 0 ω := by
      rw [Root.rootCutoffShift, ite_eq_left hw]
      congr 1
      funext y
      rw [coeffField_eq_add_shellBand M.nu ω (l + 2) 0 y, add_sub_cancel_left]
    rw [hK] at h
    refine (show cubeError M 0 x (l + 2) (1 / 32) ω ≤ _ from h).trans ?_
    set E := homogErrorS (1 / 32) 1 x (l + 2) (coeffField M.nu (l + 2) ω).toFun (sigmaBar M (l + 2))
    set B := (skewSize (sigmaBar M (l + 2)) (l + 2) (cube x (l + 2)) (shellBand ω (l + 2) 0)).toReal
    calc C₁ * (1 + E + B) ^ 2 * (E + B) ≤ C₁ * 2 ^ 2 * (2 * η) := by
          gcongr
          · linarith only [hE, hB, hη₁]
          · linarith only [hE, hB]
      _ = _ := by ring
  -- the two solutions with the affine datum, for the fields `a_0` and `a_w`
  obtain ⟨F₁, hF₁, -, hm₁, ho₁, hen⟩ := H₃ M ω x (l + 2) 0 (he₀.trans hη₂) ζ
  obtain ⟨F, hF, hFg, hm, ho, -⟩ := H₃ M ω x (l + 2) (l + 2) (he.trans (by linarith only [hη₁])) ζ
  have hz := vecNorm_nonneg ζ
  set z := vecNorm ζ
  set A := (3 : ℝ) ^ (-(l + 2)) * normalizedL2On (cube x (l + 2))
    (fun y ↦ u.toFun y - affineEval c ζ y) with hAdef
  have hA : 0 ≤ A := mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  -- `F⁺ - F`
  have h₂ : (sigmaBar M (l + 2))⁻¹ * volumeAverage (cube x l) (fun y ↦ M.nu *
      vecNormSq (F₁.grad y - F.grad y)) ≤
        C₄ * ((C₃ * (8 * C₁ + 1)) ^ 2 + 9 * (d : ℝ) ^ 3) * (η * z) ^ 2 := by
    have h := H₄ M ω 0 x l hw (he₀.trans hη₂) (he.trans (by linarith only [hη₁])) F₁ F hF₁ hF
    have hO : cubeOscillation (cube x (l + 2)) (l + 2) (fun y ↦ F₁.toFun y - F.toFun y) ≤
        C₃ * (8 * C₁ + 1) * (η * z) := by
      have h := FirstOrder.osa_cubeOscillation_sub_le x (l + 2) hm₁ hm
      simp only [sub_sub_sub_cancel_right] at h
      refine h.trans ((add_le_add ho₁ ho).trans ?_)
      have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he₀ hz) hC₃.le
      have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hz) hC₃.le
      linarith only [h₁, h₂]
    have hO₀ : 0 ≤ cubeOscillation (cube x (l + 2)) (l + 2) (fun y ↦ F₁.toFun y - F.toFun y) :=
      mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
    have hS : ((sigmaBar M (l + 2))⁻¹ * (3 : ℝ) ^ ((0 : ℝ) * ((l + 2 : ℤ) : ℝ)) *
        Dimension.Local.upperShellSize 0 x l ω) ^ 2 ≤ (d : ℝ) ^ 3 * η ^ 2 := by
      have h : (sigmaBar M (l + 2))⁻¹ * (skewSize ((3 : ℝ) ^ ((0 : ℝ) * ((l + 2 : ℤ) : ℝ))) (l + 2)
          (cube x (l + 2)) (shellBand ω (l + 2) 0)).toReal ≤ η := by
        refine Eq.trans_le ?_ hB
        rw [zero_mul, Real.rpow_zero, skewSize, skewSize, inv_one, ENNReal.ofReal_one, one_mul,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_pos.2 hσ).le]
      have h' := pow_le_pow_left₀ (mul_nonneg (inv_pos.2 hσ).le ENNReal.toReal_nonneg) h 2
      have h3 : ((d : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (d : ℝ) ^ 3 := by
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg d), ← Real.rpow_natCast]
        norm_num
      rw [← h3, Dimension.Local.upperShellSize, zero_mul, Real.rpow_zero, mul_one]
      rw [zero_mul, Real.rpow_zero] at h'
      have := mul_le_mul_of_nonneg_left h' (sq_nonneg ((d : ℝ) ^ (3 / 2 : ℝ)))
      linarith only [this]
    have h₁ := pow_le_pow_left₀ hO₀ hO 2
    rw [inv_mul_le_iff₀ hσ]
    refine h.trans ?_
    have h₂ := mul_le_mul hS hen
      (Dimension.Local.volumeAverage_energy_nonneg M.nu_pos.le _ _) (by positivity)
    have h₃ := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left h₁ hσ.le) h₂) hC₄.le
    linarith only [h₃]
  -- `u - F⁺`
  have h₁ : (sigmaBar M (l + 2))⁻¹ * volumeAverage (cube x l) (fun y ↦ M.nu *
      vecNormSq (u.grad y - F₁.grad y)) ≤
        16 * C₂ * (1 + 8 * C₁ * C₃) ^ 2 * (A + η * z) ^ 2 := by
    have : IsFiniteMeasure (volumeMeasureOn (cube x (l + 2))) := isFiniteMeasure_restrict.2 hfin
    let v := u.addConst (-c)
    have hgr : v.grad = u.grad := funext fun p ↦ H1Function.grad_addConst _ _ p
    have hv : IsDivFormWeakSolutionOn (coeffField M.nu 0 ω).toFun (cube x (l + 2)) v 0 :=
      fun φ ↦ by
        rw [hgr]
        exact hu φ
    have hvf (y : Vec d) : v.toFun y - vecDot ζ y = u.toFun y - affineEval c ζ y := by
      change u.toFun y + -c - vecDot ζ y = u.toFun y - (c + vecDot ζ y)
      ring
    have hsol := weak_sub ha MemLp.zero MemLp.zero hv hF₁
    rw [sub_zero] at hsol
    have hs : ∀ᵐ p ∂volume.restrict (cube x (l + 2)),
        symmPart (coeffField M.nu 0 ω p) = M.nu • (1 : Mat d) := .of_forall fun p ↦
      FirstOrder.osa_symmPart_coeffField M.nu 0 ω p
    have h := H₂ x (l + 2)
    rw [compare_rotCube_one] at h
    have h := h _ ha M.nu M.nu_pos hs _ (Root.rootCutoffShift_isSkew M.nu 1 x (l + 2) 0 ω)
      (sigmaBar M (l + 2)) 2 hσ
      (by
        have h' : homogErrorS (1 / 32) 1 x (l + 2) (fun p ↦ coeffField M.nu 0 ω p -
          Root.rootCutoffShift M.nu 1 x (l + 2) 0 ω) (sigmaBar M (l + 2)) ≤ 1 := he₀.trans hη₂
        linarith only [h']) _ hsol x (by simp only [sub_self, norm_zero]; positivity)
    rw [compare_rotCube_one, add_sub_cancel_right, H1Function.sub_toFun, H1Function.sub_grad, hgr,
      ← volumeAverage_smul] at h
    have hmu : MemLp (fun y ↦ v.toFun y - vecDot ζ y) 2 (volume.restrict (cube x (l + 2))) := by
      have h := v.memL2.sub (F₁.memL2.sub hm₁)
      have hfun : (fun y ↦ v.toFun y - vecDot ζ y) =
          v.toFun - (F₁.toFun - fun y ↦ F₁.toFun y - vecDot ζ y) :=
        funext fun y ↦ congrArg (v.toFun y - ·) (sub_sub_cancel (F₁.toFun y) (vecDot ζ y)).symm
      rw [hfun]
      exact h
    have hO : cubeOscillation (cube x (l + 2)) (l + 2) (fun y ↦ v.toFun y - F₁.toFun y) ≤
        (1 + 8 * C₁ * C₃) * (A + η * z) := by
      have h := FirstOrder.osa_cubeOscillation_sub_le x (l + 2) hmu hm₁
      simp only [sub_sub_sub_cancel_right] at h
      have h' : cubeOscillation (cube x (l + 2)) (l + 2) (fun y ↦ v.toFun y - vecDot ζ y) ≤ A := by
        have h := compare_average_sq_sub_le hvol₀ hfin hmu 0
        simp only [sub_zero, hvf] at h
        simp only [hvf]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by positivity)
      have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he₀ hz) hC₃.le
      have h₂ : 0 ≤ C₁ * C₃ * A := by positivity
      have h₃ : 0 ≤ η * z := by positivity
      linarith only [h, h', ho₁, h₁, h₂, h₃]
    have h₁ := pow_le_pow_left₀ (mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)) hO 2
    rw [inv_mul_le_iff₀ hσ]
    refine h.trans ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq ?_)
    ring
  -- the sum
  have hsub : cube x l ⊆ cube x (l + 2) := chainA_cube_subset x (by lia)
  have hL (f : H1Function (cube x (l + 2))) : MemVectorL2 (cube x l) f.grad :=
    f.grad_memVectorL2.mono_measure (Measure.restrict_mono hsub le_rfl)
  have h := compare_average_vecNormSq_add_le (F := fun y ↦ u.grad y - F₁.grad y)
    (G := fun y ↦ F₁.grad y - F.grad y) (H := fun y ↦ u.grad y - F.grad y)
    ((hL u).sub (hL F₁)) ((hL F₁).sub (hL F)) (fun y ↦ (sub_add_sub_cancel _ _ _).symm)
    ((hL u).sub (hL F))
  have hmul (G : Vec d → Vec d) : volumeAverage (cube x l) (fun y ↦ M.nu * vecNormSq (G y)) =
      M.nu * volumeAverage (cube x l) fun y ↦ vecNormSq (G y) := volumeAverage_smul _ _ _
  have hgrad : volumeAverage (cube x l) (fun y ↦ M.nu * vecNormSq (u.grad y -
      solutionGrad (cube x (l + 2)) (cube_isDomain x (l + 2)) (coeffField M.nu (l + 2) ω)
        (coeffField_isUniformlyElliptic M.nu_pos (l + 2) ω (cube_isDomain x (l + 2)).2.1) ζ 0 y)) =
      volumeAverage (cube x l) fun y ↦ M.nu * vecNormSq (u.grad y - F.grad y) := by
    refine congrArg (_ * ·) (integral_congr_ae ?_)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hFg] with y hy
    rw [hy]
  have h := mul_le_mul_of_nonneg_left h (mul_nonneg (inv_pos.2 hσ).le M.nu_pos.le)
  have hmono : C₄ * ((C₃ * (8 * C₁ + 1)) ^ 2 + 9 * (d : ℝ) ^ 3) * (η * z) ^ 2 ≤
      C₄ * ((C₃ * (8 * C₁ + 1)) ^ 2 + 9 * (d : ℝ) ^ 3) * (A + η * z) ^ 2 := by
    gcongr
    exact le_add_of_nonneg_left hA
  rw [hmul] at h₁ h₂
  rw [hgrad, hmul]
  linarith only [h, h₁, h₂, hmono]

end ScalarMultifractal.One.Blocks
