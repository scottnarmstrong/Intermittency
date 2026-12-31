module

public import SpontaneousStochasticity.Localexit.Bump
public import Algsuperdiff.Section5.Support.FieldDivergenceTest
public import Homogenization.Sobolev.Foundations.Cutoff.Euclidean
import Homogenization.Sobolev.Foundations.Cutoff.DerivativeBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # A smooth radial Poisson subsolution for a target bump -/

public section

namespace SpontaneousStochasticity.Localexit

open Homogenization Algsuperdiff.Section5.Support

variable {d : ℕ}

private noncomputable def radialExp (B : ℝ) (z x : Vec d) : ℝ :=
  Real.exp (-B * euclideanSqDist x z)

private theorem radialExp_smooth (B : ℝ) (z : Vec d) :
    ContDiff ℝ (⊤ : ℕ∞) (radialExp B z) :=
  ((contDiff_const (c := -B)).mul (contDiff_euclideanSqDist_left z)).exp

private theorem fderiv_radialExp (B : ℝ) (z x : Vec d) (i : Fin d) :
    fderiv ℝ (radialExp B z) x (basisVec i) = radialExp B z x * (-B * (2 * (x i - z i))) := by
  have hd := (contDiff_euclideanSqDist_left z).differentiable (by simp) x
  unfold radialExp
  rw [fderiv_exp (hd.const_mul _), fderiv_const_mul hd]
  simp only [smul_apply, smul_eq_mul, fderiv_euclideanSqDist_apply_basisVec]

/-- A translated radial barrier, zero at distance (1/3). -/
noncomputable def localexitRadialBarrier (B A : ℝ) (z x : Vec d) : ℝ :=
  A * (radialExp B z x - Real.exp (-B / 9))

theorem localexitRadialBarrier_contDiff (B A : ℝ) (z : Vec d) :
    ContDiff ℝ (⊤ : ℕ∞) (localexitRadialBarrier B A z) :=
  (contDiff_const (c := A)).mul ((radialExp_smooth B z).sub contDiff_const)

private theorem fderiv_localexitRadialBarrier (B A : ℝ) (z : Vec d) (i : Fin d) :
    (fun x => fderiv ℝ (localexitRadialBarrier B A z) x (basisVec i)) =
      fun x => (-2 * A * B) * (radialExp B z x * (x i - z i)) := by
  funext x
  have h := (radialExp_smooth B z).differentiable (by simp) x
  unfold localexitRadialBarrier
  rw [fderiv_const_mul (a := fun w => radialExp B z w - Real.exp (-B / 9))
    (h.sub (differentiableAt_const _)), fderiv_sub_const]
  simp only [smul_apply, smul_eq_mul, fderiv_radialExp]
  ring

private theorem localexitRadial_div (B A : ℝ) (z x : Vec d) :
    vecFieldDiv (fun x i => fderiv ℝ (localexitRadialBarrier B A z) x (basisVec i)) x =
      (2 * A * B) * (radialExp B z x * (2 * B * euclideanSqDist x z - d)) := by
  have hd := (radialExp_smooth B z).differentiable (by simp) x
  have hcoord (i : Fin d) :
      fderiv ℝ (fun x => x i - z i) x (basisVec i) = 1 := by
    simpa using fderiv_coord_sub_const_apply_basisVec i i z x
  have he (i : Fin d) :
      fderiv ℝ (fun w => fderiv ℝ (localexitRadialBarrier B A z) w (basisVec i)) x (basisVec i) =
        (2 * A * B) * (radialExp B z x * (2 * B * (x i - z i) ^ 2 - 1)) := by
    have hc : DifferentiableAt ℝ (fun w : Vec d => w i - z i) x :=
      (differentiableAt_apply i x).sub (differentiableAt_const _)
    rw [fderiv_localexitRadialBarrier,
      fderiv_const_mul (a := fun w => radialExp B z w * (w i - z i)) (hd.mul hc),
      fderiv_fun_mul hd hc]
    simp only [smul_apply, add_apply, smul_eq_mul,
      fderiv_radialExp, hcoord]
    ring
  simp only [vecFieldDiv, he, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_one]
  unfold euclideanSqDist vecNormSq vecDot
  simp only [Pi.sub_apply, pow_two]

theorem localexitRadialBarrier_nonpos {B A : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A)
    {z x : Vec d} (hx : x ∉ euclideanBall z (1 / 3)) :
    localexitRadialBarrier B A z x ≤ 0 := by
  have hx' : (1 / 3 : ℝ) ^ 2 ≤ euclideanSqDist x z := le_of_not_gt hx
  unfold localexitRadialBarrier radialExp
  apply mul_nonpos_of_nonneg_of_nonpos hA
  apply sub_nonpos.mpr
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left hx' hB]

/-- The subsolution lies below the bump in the equation and is uniformly
positive on the ball of radius (1/4). -/
theorem localexit_radial_parameters (d : ℕ) (hd : 2 ≤ d) :
    ∃ B A c : ℝ, 0 < B ∧ 0 < A ∧ 0 < c ∧
      ∀ z x : Vec d,
        (-vecFieldDiv (fun w i => fderiv ℝ (localexitRadialBarrier B A z) w (basisVec i)) x ≤
          goodCubeBump z x) ∧
        (x ∈ euclideanBall z (1 / 4) → 2 * c ≤ localexitRadialBarrier B A z x) := by
  let B : ℝ := 2048 * d
  let A : ℝ := (2 * B * d)⁻¹
  let c : ℝ := A * (Real.exp (-B / 16) - Real.exp (-B / 9)) / 2
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hB : 0 < B := by unfold B; positivity
  have hA : 0 < A := by unfold A; positivity
  have hc : 0 < c := by
    refine half_pos (mul_pos hA (sub_pos.mpr (Real.exp_lt_exp.mpr ?_)))
    linarith only [hB]
  refine ⟨B, A, c, hB, hA, hc, fun z x => ⟨?_, ?_⟩⟩
  · rw [localexitRadial_div]
    have hR : 0 ≤ euclideanSqDist x z := vecNormSq_nonneg _
    have hExp : radialExp B z x ≤ 1 := by
      unfold radialExp
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB.le) hR)
    have hExp0 : 0 ≤ radialExp B z x := (Real.exp_pos _).le
    have hCA : 0 ≤ 2 * A * B := by positivity
    by_cases h : euclideanDist x z ≤ 1 / 64
    · rw [goodCubeBump_eq_one _ _ h, ← mul_neg, ← mul_neg, neg_sub]
      calc
        _ ≤ (2 * A * B) * (radialExp B z x * d) := by gcongr; exact sub_le_self _ (by positivity)
        _ ≤ (2 * A * B) * (1 * d) := by gcongr
        _ = 1 := by unfold A; field_simp
    · refine (neg_nonpos.mpr (mul_nonneg hCA (mul_nonneg hExp0 ?_))).trans
        (goodCubeBump_nonneg z x)
      have hr : (1 / 64 : ℝ) ^ 2 ≤ euclideanSqDist x z := by
        rw [euclideanSqDist_eq_euclideanDist_sq]
        exact pow_le_pow_left₀ (by norm_num) (le_of_not_ge h) 2
      have hh := mul_le_mul_of_nonneg_left hr hd'.le
      dsimp only [B]
      linarith only [hh]
  · intro hx
    have hx' : euclideanSqDist x z < (1 / 4 : ℝ) ^ 2 := hx
    unfold c localexitRadialBarrier radialExp
    rw [show ∀ u : ℝ, 2 * (u / 2) = u by intro; ring]
    apply mul_le_mul_of_nonneg_left _ hA.le
    apply sub_le_sub_right
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hx'.le hB.le]

end SpontaneousStochasticity.Localexit
