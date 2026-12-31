module

public import AnomalousScaling.TwoLevel.Defs.Pythagoras
public import AnomalousScaling.Frozen.Defs.affineSlope
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.TwoLevel.B4.GradientOscillation
import AnomalousScaling.TwoLevel.ChainB.Oscillation
import AnomalousScaling.Prelim.CountGeo.Paths

/-! # The affine fit of the shift solution

Subtract the affine function with the prescribed slope. The mean-zero
Poincaré estimate controls its oscillation, and the affine projection
then bounds both the slope difference and the excess.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.FirstOrder AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.Separation

variable {d : ℕ} [NeZero d]

/-- On a cube, a coordinatewise essential bound on the gradient minus a fixed slope
controls the distance of the best-fit slope to that fixed slope and the affine excess. -/
theorem qidirC_projection (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) (i : ℤ)
      (u : H1Function (cube z i)) (e : Vec d) {K : ℝ}, 0 ≤ K →
      (∀ᵐ x ∂volume.restrict (cube z i), ∀ k, |u.grad x k - e k| ≤ K) →
      vecNorm (affineSlope (cube z i) (cube_isDomain z i) (u.memL2.toLp u.toFun) - e) +
        affineExcessScaled i (cube z i) u.toFun ≤ C * K := by
  obtain ⟨C, hC, hosc⟩ := exists_twoRem_averagedOscillation_le_of_grad d
  refine ⟨15 * C, by positivity, fun z i u e K hK hg ↦ ?_⟩
  let V := cube z i
  have hbox := isBox_cube z i
  let : IsFiniteMeasure (volumeMeasureOn V) :=
    isFiniteMeasure_restrict.2 hbox.isBounded.measure_lt_top.ne
  let ℓ : H1Function V := H1Function.affineOnIsSobolevRegularDomain hbox.isDomain.isSobolevRegularDomain e
  let v := u - ℓ
  have hℓ (x : Vec d) : ℓ.toFun x = affineEval 0 e x := by
    dsimp only [ℓ]
    rw [H1Function.affineOnIsSobolevRegularDomain_apply, affineEval, zero_add]
    rfl
  have hv : ∀ᵐ x ∂volume.restrict V, ∀ k, |v.grad x k| ≤ K := by
    filter_upwards [hg] with x hx k
    simpa only [v, H1Function.sub_grad, Pi.sub_apply, ℓ,
      H1Function.affineOnIsSobolevRegularDomain_grad] using hx k
  have hosc' := hosc z i v hK hv hbox.measurableSet (V := V) Set.Subset.rfl (i + 1)
  have hcub (x : Vec d) (hx : x ∈ V) : V ⊆ cube x (i + 1) := by
    intro y hy
    have hxy := mem_cube_iff_norm_sub_lt.1 hx
    have hyy := mem_cube_iff_norm_sub_lt.1 hy
    apply mem_cube_iff_norm_sub_lt.2
    rw [zpow_add₀ three_ne_zero, zpow_one, ← sub_sub_sub_cancel_right y x z]
    have hn := norm_sub_le (y - z) (x - z)
    have hp : 0 < (3 : ℝ) ^ i := zpow_pos three_pos i
    linarith only [hn, hxy, hyy, hp]
  have havg : averagedOscillation z i (i + 1) v.toFun V = cubeOscillation V i v.toFun := by
    have he : ∀ᵐ x ∂volume.restrict V, chainOsc z i v.toFun (i + 1) x =
        cubeOscillation V i v.toFun := by
      filter_upwards [ae_restrict_mem hbox.measurableSet] with x hx
      rw [chainOsc, min_eq_right (by omega : i ≤ i + 1), Set.inter_eq_right.mpr (hcub x hx)]
    change Real.sqrt ((volume V).toReal⁻¹ *
      ∫ x in V, chainOsc z i v.toFun (i + 1) x ^ 2) = _
    rw [integral_congr_ae (he.mono fun x hx ↦ congrArg (fun r : ℝ ↦ r ^ 2) hx),
      setIntegral_const, smul_eq_mul, measureReal_def, inv_mul_cancel_left₀ hbox.volume_toReal_pos.ne',
      Real.sqrt_sq (show 0 ≤ cubeOscillation V i v.toFun from
        mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _))]
  have hMv : cubeOscillation V i v.toFun ≤ C * K := havg ▸ hosc'
  let uL := u.memL2.toLp u.toFun
  let ℓL := ℓ.memL2.toLp ℓ.toFun
  let vL := v.memL2.toLp v.toFun
  let fit := affineSlope V (cube_isDomain z i)
  have hℓfit : fit ℓL = e := by
    symm
    apply (eq_affineSlope_iff V (cube_isDomain z i) ℓL e).2
    have hdist : affineDistOn V ℓL 0 e = 0 := by
      unfold affineDistOn normalizedL2On volumeAverage
      have hzero : (∫ x in V, (ℓL x - affineEval 0 e x) ^ 2) = 0 := by
        calc
          _ = ∫ _x in V, (0 : ℝ) := by
            apply integral_congr_ae
            filter_upwards [ℓ.memL2.coeFn_toLp] with x hx
            rw [hx, hℓ, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
          _ = _ := integral_zero _ _
      rw [hzero, mul_zero, Real.sqrt_zero]
    refine ⟨0, hdist.trans ?_⟩
    exact (le_antisymm ((affineExcessRaw_le_affineDistOn V ℓL 0 e).trans_eq hdist)
      (affineExcessRaw_nonneg V ℓL)).symm
  have huv : uL = vL + ℓL := by
    apply Lp.ext
    filter_upwards [u.memL2.coeFn_toLp, v.memL2.coeFn_toLp, ℓ.memL2.coeFn_toLp,
      Lp.coeFn_add vL ℓL] with x hu hvx hℓx ha
    rw [ha, Pi.add_apply, hu, hvx, hℓx]
    simp only [v, H1Function.sub_toFun, sub_add_cancel]
  have hfit : fit uL - e = fit vL := by
    have hadd : fit (vL + ℓL) = fit vL + fit ℓL :=
      (osa_isLinearMap_affineSlope (cube_isDomain z i)).map_add vL ℓL
    rw [huv, hadd, hℓfit, add_sub_cancel_right]
  have hdist : affineDistOn V u.toFun (volumeAverage V v.toFun) e =
      normalizedL2On V (fun x ↦ v.toFun x - volumeAverage V v.toFun) := by
    unfold affineDistOn
    congr 1
    funext x
    rw [show v.toFun x = u.toFun x - affineEval 0 e x by
      simp only [v, H1Function.sub_toFun, hℓ]]
    simp only [affineEval, zero_add]
    ring
  have hE : affineExcessScaled i V u.toFun ≤ cubeOscillation V i v.toFun := by
    unfold affineExcessScaled cubeOscillation
    exact mul_le_mul_of_nonneg_left
      ((affineExcessRaw_le_affineDistOn V u.toFun _ e).trans_eq hdist) (by positivity)
  change vecNorm (fit uL - e) + affineExcessScaled i V u.toFun ≤ _
  rw [hfit]
  have hs := osa_vecNorm_affineSlope_le z i v.memL2
  linarith only [hs, hE, hMv]

end QuenchedIntermittency.Separation
