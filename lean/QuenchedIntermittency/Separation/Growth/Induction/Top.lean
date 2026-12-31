module

public import QuenchedIntermittency.Separation.Growth.Errors.InnerFit
public import AnomalousScaling.TwoLevel.WindowAB.Top
public import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainB.ShellBounds

/-! # The initial observation for the downward induction

The affine Dirichlet defect on the outer cube controls both the scaled
excess on that cube and the slope two scales below, as used in Proposition 10.3, Step 4
(`08-separation.tex:115`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.FirstOrder AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.Separation

/-- The top observation slope differs from a unit affine boundary datum by at most a
dimensional multiple of the coefficient error at (t=1/64). -/
theorem qigrowB_top (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (A : CoeffField d),
      let U := cube (0 : Vec d) m
      IsUniformlyElliptic U A → ∀ ν : ℝ, 0 < ν →
      (∀ᵐ x ∂volume.restrict U, symmPart (A x) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ e : Vec d, vecNorm e = 1 →
      ∀ u : H1Function U, IsDivFormWeakSolutionOn A U u 0 →
      (∃ w : H10Function U, w.toH1Function.toFun =ᵐ[volume.restrict U] fun x ↦ u.toFun x - vecDot e x) →
      let err := homogErrorS (1 / 64) 1 0 m A σ
      err ≤ 1 / 4 →
      let W := cube (0 : Vec d) (m - 2)
      let hL := u.memL2.mono_measure (Measure.restrict_mono
        (compare_cube_mono (0 : Vec d) (show m - 2 ≤ m by omega)) le_rfl)
      vecNorm (affineSlope W (cube_isDomain 0 (m - 2)) (hL.toLp u.toFun) - e) +
        affineExcessScaled m U u.toFun ≤ C * err := by
  obtain ⟨C, hC, hdefect⟩ := exists_two_window_top_defect d hd
  let D := 9 * Real.sqrt ((9 : ℝ) ^ d)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨(1 + 14 * D) * (30 * C), by positivity, ?_⟩
  intro m A U hA ν hν hsymm σ hσ e he u hu hbc err herr W hL
  let : IsFiniteMeasure (volumeMeasureOn U) :=
    (isBox_cube (0 : Vec d) m).isDomain.isBoundedDomain.isFiniteMeasure_restrict_volume
  let ell : H1Function U :=
    H1Function.affineOnIsSobolevRegularDomain (isBox_cube (0 : Vec d) m).isDomain.isSobolevRegularDomain e
  have hell : ell.toFun = affineEval 0 e := by
    funext x
    dsimp only [ell]
    rw [H1Function.affineOnIsSobolevRegularDomain_apply, affineEval, zero_add]
    rfl
  have hzero : (0 : H1Function U).toFun = 0 := rfl
  have hLpzero : (0 : H1Function U).memL2.toLp (0 : H1Function U).toFun = 0 := by
    exact MemLp.toLp_zero _
  have hslope0 : affineSlope U (cube_isDomain 0 m) 0 = 0 :=
    (osa_isLinearMap_affineSlope (cube_isDomain (0 : Vec d) m)).map_zero
  have hraw0 : affineExcessRaw U 0 = 0 := by
    refine le_antisymm ((affineExcessRaw_le_affineDistOn U 0 0 0).trans_eq ?_)
      (affineExcessRaw_nonneg ..)
    simp [affineDistOn, affineEval, vecDot, normalizedL2On, volumeAverage]
  have hE0 : affineExcessScaled m U (0 : H1Function U).toFun = 0 := by
    rw [affineExcessScaled, hzero, hraw0, mul_zero]
  have hfit := qigrowA_inner_fit m u ell 0 0 0 e 0 hell
  dsimp only at hfit
  rw [hLpzero, hslope0, hE0, add_zero, sub_zero, show vecNorm (0 : Vec d) = 0 by simp [vecNorm],
    add_zero, zero_add, sub_zero, sub_zero, H1Function.sub_toFun, hell] at hfit
  simp only [affineEval, zero_add] at hfit
  have h0 := hdefect 0 m A hA ν hν hsymm σ hσ e he u hu hbc
  let err' := homogErrorS (1 / 16) 1 0 m A σ
  have hminor : err' ≤ err := homogErrorS_antitone (by norm_num) (by norm_num) ..
  have hnonneg : 0 ≤ err' := homogErrorS_nonneg (by norm_num) ..
  have hsmall : err' * (1 + 2 * err') ≤ 2 * err := by
    have hh := mul_le_mul_of_nonneg_left (show 1 + 2 * err' ≤ 2 by linarith only [hminor, herr]) hnonneg
    linarith only [hh, hminor]
  have hb : C * err' * (1 + 2 * err') ≤ C * (2 * err) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsmall hC.le
  have hm := hfit.trans ((mul_le_mul_of_nonneg_left (h0.trans hb) (by norm_num : (0 : ℝ) ≤ 15)).trans_eq
    (show 15 * (C * (2 * err)) = 30 * C * err by ring))
  let ξ := affineSlope U (cube_isDomain 0 m) (u.memL2.toLp u.toFun)
  let ξ' := affineSlope W (cube_isDomain 0 (m - 2)) (hL.toLp u.toFun)
  let E := affineExcessScaled m U u.toFun
  obtain ⟨_, hmin⟩ := affineMinimizer_toLp (cube_isDomain (0 : Vec d) m) u.memL2
  obtain ⟨_, hmin'⟩ := affineMinimizer_toLp (cube_isDomain (0 : Vec d) (m - 2)) hL
  have hsub : W ⊆ U := compare_cube_mono 0 (by omega)
  have hchange := vecNorm_slope_sub_le_of_subset_box (isBox_cube (0 : Vec d) m)
    (isBox_cube 0 (m - 2)) hsub u.memL2 hmin hmin'
  have hv : (3 : ℝ) ^ (m - (m - 2)) * Real.sqrt ((volume U).toReal / (volume W).toReal) = D := by
    simp only [U, W, chain_volume_cube, ← div_pow]
    rw [← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), show m - (m - 2) = 2 by omega]
    norm_num [D]
  rw [hv] at hchange
  have htri : vecNorm (ξ' - e) ≤ vecNorm (ξ' - ξ) + vecNorm (ξ - e) := by
    simpa only [sub_add_sub_cancel] using chain_vecNorm_add_le (ξ' - ξ) (ξ - e)
  have h := mul_le_mul_of_nonneg_left hm (show 0 ≤ 1 + 14 * D by positivity)
  change vecNorm (ξ' - e) + E ≤ _
  nlinarith only [h, htri, hchange, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 14) hD)
    (vecNorm_nonneg (ξ - e))]

end QuenchedIntermittency.Separation
