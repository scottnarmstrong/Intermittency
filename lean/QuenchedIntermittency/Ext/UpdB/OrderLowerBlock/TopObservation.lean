module

public import AnomalousScaling.Frozen.Defs.affineSlope
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.TwoLevel.WindowAB.Top
public import AnomalousScaling.TwoLevel.Defs.Pythagoras
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.Exports.ABKInputsP3
import QuenchedIntermittency.Separation.Growth.Errors.InnerFit

/-! # The first observation of the induction

Section 11, Step 6f, "At the top" (`12-order.tex:349`): the solution `u` on `y + □_m` with the
affine boundary values `e·x` is close to `e·x` on every smaller cube `x₀ + □_v ⊆ y + □_m`. The two
cubes need not be concentric. The observation cube is centred at `0`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open AnomalousScaling AnomalousScaling.FirstOrder AnomalousScaling.TwoLevel
open QuenchedIntermittency.Separation

namespace QuenchedIntermittency.OrderLowerBlock

/-- If the error of the field on `y + □_m` at the index `1/32` is at most one, then on `□_v`, with
`v = m - N` and `□_v ⊆ y + □_m`, the slope of `u` minus `e` and the excess of `u` are at most a
multiple of the error, with a constant which depends on `d` and `N`. -/
theorem exists_observation_top (d : ℕ) [NeZero d] (hd : 2 ≤ d) (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (y : Vec d) (m v : ℤ), m = v + N →
      ∀ hsub : cube (0 : Vec d) v ⊆ cube y m, ∀ A : CoeffField d,
      IsUniformlyElliptic (cube y m) A → ∀ ν : ℝ, 0 < ν →
      (∀ᵐ x ∂volume.restrict (cube y m), symmPart (A x) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ e : Vec d, vecNorm e = 1 →
      ∀ u : H1Function (cube y m), IsDivFormWeakSolutionOn A (cube y m) u 0 →
      (∃ w : H10Function (cube y m), w.toH1Function.toFun =ᵐ[volume.restrict (cube y m)]
        fun x ↦ u.toFun x - vecDot e x) →
      let err := homogErrorS (1 / 32) 1 y m A σ
      err ≤ 1 →
      let hL := u.memL2.mono_measure (Measure.restrict_mono hsub le_rfl)
      vecNorm (affineSlope (cube 0 v) (cube_isDomain 0 v) (hL.toLp u.toFun) - e) +
        affineExcessScaled v (cube 0 v) u.toFun ≤ C * err := by
  obtain ⟨C, hC, hdefect⟩ := exists_two_window_top_defect d hd
  set D : ℝ := (3 : ℝ) ^ N * Real.sqrt (((3 : ℝ) ^ N) ^ d) with hDdef
  have hD : 0 ≤ D := by positivity
  refine ⟨1 + 45 * D * C, le_add_of_nonneg_right (by positivity), ?_⟩
  intro y m v hmv hsub A hA ν hν hsymm σ hσ e he u hu hbc err herr hL
  let U := cube y m
  let W := cube (0 : Vec d) v
  let : IsFiniteMeasure (volumeMeasureOn U) :=
    (isBox_cube y m).isDomain.isBoundedDomain.isFiniteMeasure_restrict_volume
  let ℓ : H1Function U :=
    H1Function.affineOnIsSobolevRegularDomain (isBox_cube y m).isDomain.isSobolevRegularDomain e
  have hℓ : ℓ.toFun = affineEval 0 e := by
    funext x
    dsimp only [ℓ]
    rw [H1Function.affineOnIsSobolevRegularDomain_apply, affineEval, zero_add]
    rfl
  have hWo := (cube_isDomain (0 : Vec d) v).1
  let u' := u.restrict hWo hsub
  let ℓ' := ℓ.restrict hWo hsub
  let ψ := u' - ℓ'
  -- the oscillation of the defect on the two cubes
  have hψf : ψ.toFun = fun x ↦ u.toFun x - vecDot e x := by
    funext x
    have h : ψ.toFun x = u.toFun x - ℓ.toFun x := by
      rw [H1Function.sub_toFun]
      rfl
    rw [h, hℓ, affineEval, zero_add]
  have hdU : MemLp (fun x ↦ u.toFun x - vecDot e x) 2 (volume.restrict U) := by
    have h := u.memL2.sub ℓ.memL2
    refine h.ae_eq (.of_forall fun x ↦ ?_)
    change u.toFun x - ℓ.toFun x = _
    rw [hℓ, affineEval, zero_add]
  have hosc : cubeOscillation W v ψ.toFun ≤ D * (3 * (C * err)) := by
    have h1 := cubeOscillation_le_of_subset_box (isBox_cube y m) (isBox_cube (0 : Vec d) v) hsub hdU
    have hvol : (3 : ℝ) ^ (m - v) * Real.sqrt ((volume U).toReal / (volume W).toReal) = D := by
      simp only [U, W, chain_volume_cube, ← div_pow]
      rw [← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), show m - v = N by omega, zpow_natCast]
    rw [hvol] at h1
    rw [hψf]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hD)
    have h2 := hdefect y m A hA ν hν hsymm σ hσ e he u hu hbc
    have h3 : cubeOscillation U m (fun x ↦ u.toFun x - vecDot e x) ≤
        (3 : ℝ) ^ (-m) * normalizedL2On U (fun x ↦ u.toFun x - vecDot e x) := by
      have h4 := normalizedL2On_sub_average_le_sub_const
        ((cube_isDomain y m).1.measure_pos volume (cube_isDomain y m).2.2)
        (compare_cube_domain y m).2.2.1 (hdU.integrable one_le_two) hdU.integrable_sq 0
      simp only [sub_zero] at h4
      exact mul_le_mul_of_nonneg_left h4 (zpow_nonneg three_pos.le _)
    refine h3.trans (h2.trans ?_)
    let err' := homogErrorS (1 / 16) 1 y m A σ
    change C * err' * (1 + 2 * err') ≤ _
    have hminor : err' ≤ err := homogErrorS_antitone (by norm_num) (by norm_num) ..
    have hnonneg : 0 ≤ err' := homogErrorS_nonneg (by norm_num) ..
    have herr0 : 0 ≤ err := hnonneg.trans hminor
    calc C * err' * (1 + 2 * err') ≤ C * err * (1 + 2 * 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hminor hC.le)
            (by linarith only [hminor, herr]) (by linarith only [hnonneg])
            (mul_nonneg hC.le herr0)
      _ = _ := by ring
  -- the affine fit of `u = ℓ + ψ` on the small cube
  have hfit := qigrowA_inner_fit v u' ℓ' ψ 0 0 e 0 hℓ
  have hR : (u' - ℓ' - ψ - 0 : H1Function W).toFun = 0 := by
    simp only [ψ, sub_self, H1Function.zero_toFun]
  have hz : (0 : H1Function W).memL2.toLp (0 : H1Function W).toFun = 0 := MemLp.toLp_zero _
  have hs0 : affineSlope W (cube_isDomain 0 v) 0 = 0 :=
    (osa_isLinearMap_affineSlope (cube_isDomain (0 : Vec d) v)).map_zero
  have hE0 : affineExcessScaled v W (0 : H1Function W).toFun = 0 := by
    have h1 : affineExcessRaw W (0 : H1Function W).toFun = 0 := by
      refine le_antisymm ((affineExcessRaw_le_affineDistOn W _ 0 0).trans_eq ?_)
        (affineExcessRaw_nonneg ..)
      simp [affineDistOn, affineEval, vecDot, normalizedL2On, volumeAverage]
    rw [affineExcessScaled, h1, mul_zero]
  have hn0 : normalizedL2On W (0 : Vec d → ℝ) = 0 := by simp [normalizedL2On, volumeAverage]
  dsimp only at hfit
  rw [hz, hs0, hE0, hR, hn0, mul_zero, mul_zero, add_zero, add_zero, add_zero, sub_zero,
    show vecNorm (0 : Vec d) = 0 by simp [vecNorm], add_zero] at hfit
  have h1 := osa_vecNorm_affineSlope_le 0 v ψ.memL2
  have h2 : affineExcessScaled v W ψ.toFun ≤ cubeOscillation W v ψ.toFun :=
    mul_le_mul_of_nonneg_left (affineExcessRaw_le_normalizedL2On_sub_const _ _ _)
      (zpow_nonneg three_pos.le _)
  have herr0 : 0 ≤ err := homogErrorS_nonneg (by norm_num) ..
  refine hfit.trans ?_
  linarith only [h1, h2, hosc, herr0]

end QuenchedIntermittency.OrderLowerBlock
