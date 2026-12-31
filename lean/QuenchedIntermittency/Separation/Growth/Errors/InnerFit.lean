module

public import QuenchedIntermittency.Separation.Growth.Errors.Affine
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.Frozen.eq_affineSlope_iff
import AnomalousScaling.Exports.LagrangianP2

/-! # Affine readout of the active-shell decomposition on the inner cube -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open AnomalousScaling AnomalousScaling.FirstOrder AnomalousScaling.TwoLevel
open scoped ENNReal

namespace QuenchedIntermittency.Separation

/-- On the readout cube, the slope and excess errors add across the Poisson
and harmonic terms, with a dimensional (L^2) cost for the remaining term. -/
theorem qigrowA_inner_fit {d : ℕ} [NeZero d] (r : ℤ) :
    let V := cube (0 : Vec d) r
    ∀ (u ell ψ h : H1Function V) (c : ℝ) (ξ b : Vec d),
      ell.toFun = affineEval c ξ →
      let fit (w : H1Function V) := affineSlope V (cube_isDomain 0 r) (w.memL2.toLp w.toFun)
      let E (w : H1Function V) := affineExcessScaled r V w.toFun
      let R := u - ell - ψ - h
      vecNorm (fit u - (ξ + b)) + E u ≤
        (vecNorm (fit ψ - b) + E ψ) + (vecNorm (fit h) + E h) +
          15 * ((3 : ℝ) ^ (-r) * normalizedL2On V R.toFun) := by
  intro V u ell ψ h c ξ b hell fit E R
  let dom := cube_isDomain (0 : Vec d) r
  have hv := (isBox_cube (0 : Vec d) r).volume_toReal_pos
  have htop : volume V ≠ ∞ := dom.2.1.measure_lt_top.ne
  have hpos : 0 < volume V := pos_iff_ne_zero.mpr fun hz ↦ hv.ne' (by rw [hz, ENNReal.toReal_zero])
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 htop
  have hzero : affineDistOn V ell.toFun c ξ = 0 := by
    simp [affineDistOn, hell, normalizedL2On, volumeAverage]
  have hraw : affineExcessRaw V ell.toFun = 0 :=
    le_antisymm ((affineExcessRaw_le_affineDistOn V ell.toFun c ξ).trans_eq hzero) (affineExcessRaw_nonneg _ _)
  have heq : fit ell = ξ := by
    symm
    apply ((eq_affineSlope_iff V dom (ell.memL2.toLp ell.toFun) ξ).mpr ⟨c, ?_⟩)
    unfold IsAffineMinimizer
    rw [affineDistOn_congr_ae ell.memL2.coeFn_toLp, affineExcessRaw_congr_ae ell.memL2.coeFn_toLp, hzero, hraw]
  have hsub (v w : H1Function V) : fit (v - w) = fit v - fit w := by
    have hh := (osa_isLinearMap_affineSlope dom).map_sub
      (v.memL2.toLp v.toFun) (w.memL2.toLp w.toFun)
    rw [← MemLp.toLp_sub] at hh
    have he : (v - w).memL2.toLp (v - w).toFun = (v.memL2.sub w.memL2).toLp (v.toFun - w.toFun) := by
      apply Lp.ext
      filter_upwards [(v - w).memL2.coeFn_toLp, (v.memL2.sub w.memL2).coeFn_toLp] with x hx hy
      rw [hx, hy, H1Function.sub_toFun, Pi.sub_apply]
    change affineSlope V dom ((v - w).memL2.toLp _) = _
    rw [he]
    exact hh
  have hs : fit u - (ξ + b) = (fit ψ - b + fit h) + fit R := by
    dsimp only [R]
    rw [hsub, hsub, hsub, heq]
    abel
  have hR : vecNorm (fit R) ≤ 14 * ((3 : ℝ) ^ (-r) * normalizedL2On V R.toFun) := by
    refine (osa_vecNorm_affineSlope_le 0 r R.memL2).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [sub_zero] using normalizedL2On_sub_average_le_sub_const hpos htop
      (R.memL2.integrable one_le_two) R.memL2.integrable_sq 0
  have hslope := (chain_vecNorm_add_le (fit ψ - b + fit h) (fit R)).trans
    (add_le_add (chain_vecNorm_add_le (fit ψ - b) (fit h)) hR)
  rw [← hs] at hslope
  obtain ⟨cψ, hψ⟩ := affineMinimizer_toLp dom ψ.memL2
  obtain ⟨ch, hh⟩ := affineMinimizer_toLp dom h.memL2
  let f := fun y ↦ ψ.toFun y - affineEval cψ (fit ψ) y
  let g := fun y ↦ h.toFun y - affineEval ch (fit h) y
  have hLp (a : ℝ) (v : Vec d) : MemLp (affineEval a v) 2 (volume.restrict V) := by
    let hV := (isBox_cube (0 : Vec d) r).isDomain.isSobolevRegularDomain
    simpa only [affineLiftH1_toFun, affineLift_eq_affineEval, vecDot_zero_right, sub_zero] using
      (affineLiftH1 hV (0 : Vec d) a v).memL2
  have hf := ψ.memL2.sub (hLp cψ (fit ψ))
  have hg := h.memL2.sub (hLp ch (fit h))
  have hdist : affineDistOn V u.toFun (c + cψ + ch) (ξ + fit ψ + fit h) =
      normalizedL2On V ((f + g) + R.toFun) := by
    unfold affineDistOn
    congr 1
    funext y
    simp only [R, H1Function.sub_toFun, f, g, Pi.add_apply, hell, affineEval, vecDot_add_left]
    ring
  have hE := (affineExcessRaw_le_affineDistOn V u.toFun (c + cψ + ch) (ξ + fit ψ + fit h)).trans
    (hdist.le.trans ((normalizedL2On_add_le (hf.add hg) R.memL2).trans
      (add_le_add (normalizedL2On_add_le hf hg) le_rfl)))
  change normalizedL2On V f = affineExcessRaw V ψ.toFun at hψ
  change normalizedL2On V g = affineExcessRaw V h.toFun at hh
  change _ ≤ normalizedL2On V f + normalizedL2On V g + _ at hE
  rw [hψ, hh] at hE
  have hEs := mul_le_mul_of_nonneg_left hE (zpow_nonneg three_pos.le (-r))
  simp only [mul_add] at hEs
  dsimp only [E, affineExcessScaled]
  linarith only [hslope, hEs]

end QuenchedIntermittency.Separation
