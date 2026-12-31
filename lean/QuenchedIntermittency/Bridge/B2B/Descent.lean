module

public import AnomalousScaling.Exports.Ellipticity
public import IntermittentField.Frozen.Defs.chainOscillation
public import IntermittentField.Frozen.pathError_eq_cubeError

import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.Frozen.eq_affineSlope_iff
import AnomalousScaling.LocalStability.Far.Geometry
import AnomalousScaling.Model.BlockLinear.CompareSlope
import AnomalousScaling.Model.BlockLinear.Linearity
import AnomalousScaling.TwoLevel.A2.ChildPointwise
import AnomalousScaling.TwoLevel.B4.AssemblyBasics
import AnomalousScaling.TwoLevel.ChainA.Cubes
import QuenchedIntermittency.Window.Descent.Far.Main
import AnomalousScaling.FirstOrder.OneShellA.Cap

/-! Readouts of deterministic window descent for the canonical Dirichlet solution. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open AnomalousScaling AnomalousScaling.TwoLevel IntermittentField
open DivergenceFormProcess.Form
open scoped ENNReal

namespace QuenchedIntermittency.Bridge.B2B

/-- The path estimates for Sobolev representatives give the same bounds for the canonical
solution, whose fitted slopes form a matrix close to the identity. -/
theorem window_descent_solution_bounds (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ tstar C' : ℝ, 0 < tstar ∧ tstar ≤ 1 / 4 ∧ 0 < C' ∧
      ∀ εstar : ℝ, 0 < εstar → εstar ≤ tstar →
      ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (z x : Vec d) (l s : ℤ),
        x ∈ cube z (l - 2) → s + 3 ≤ l →
        let W := cube z l
        let V := cube x
        let a := coeffField M.nu l ω
        homogErrorS (1 / 16) 1 z l a (sigmaBar M l) ≤ εstar →
        (∑ r ∈ Finset.Icc s (l - 1), pathError M.nu (sigmaBar M) ∅ 1 ω x r l) ≤ εstar →
        let u := fun e ↦ solutionFun W (cube_isDomain z l) a
          (coeffField_isUniformlyElliptic M.nu_pos l ω (cube_isDomain z l).2.1) e 0
        let f := fun e y ↦ u e y - vecDot e y
        (∀ e : Vec d, vecNorm e = 1 →
          (∀ r ∈ Finset.Icc s (l - 1), ∃ hf : MemLp (f e) 2 (volume.restrict (V r)),
            cubeOscillation (V r) r (f e) +
              vecNorm (affineSlope (V r) (cube_isDomain x r) (hf.toLp (f e))) ≤ C' * εstar) ∧
          affineExcessScaled s (V s) (u e) ≤ C' * εstar ∧
          (C' * εstar ≤ 1 / 2 → cubeOscillation (V (s + 2)) (s + 2) (u e) ≤ 1)) ∧
        ∃ (hu : ∀ e : Vec d, MemLp (u e) 2 (volume.restrict (V s))) (G : Mat d),
          (∀ e : Vec d, matVecMul G e = affineSlope (V s) (cube_isDomain x s) ((hu e).toLp (u e))) ∧
          matrixOperatorNorm (G - 1) ≤ C' * εstar := by
  classical
  obtain ⟨tstar, C', ht, ht₄, hC', HB⟩ := Window.qidesB_far d hd
  refine ⟨tstar, C', ht, ht₄, hC', ?_⟩
  intro εstar hε hεt M ω z x l s hx hs W V a htop hpath u f
  have hsub {r : ℤ} (hr : r ≤ l - 1) : V r ⊆ W := (chainA_cube_subset x hr).trans (LocalStability.loc_far_top_subset_child hx)
  let hW := cube_isDomain z l
  let hell := coeffField_isUniformlyElliptic M.nu_pos l ω hW.2.1
  have hrepr (e : Vec d) : ∃ U : H1Function W,
      U.toFun =ᵐ[volume.restrict W] u e ∧ IsDivFormWeakSolutionOn a W U 0 ∧
        ∃ w : H10Function W, w.toH1Function.toFun =ᵐ[volume.restrict W]
          fun y ↦ U.toFun y - vecDot e y := by
    exact twoRem_exists_solution_rep z l a hell e
  have humem (e : Vec d) {r : ℤ} (hr : r ≤ l - 1) : MemLp (u e) 2 (volume.restrict (V r)) := by
    obtain ⟨U, hU, _, _⟩ := hrepr e
    exact (U.memL2.ae_eq hU).mono_measure (Measure.restrict_mono (hsub hr) le_rfl)
  have hlinmem (e : Vec d) (r : ℤ) :
      MemLp (fun y ↦ vecDot e y) 2 (volume.restrict (V r)) := by
    let B := isBox_cube x r
    let : IsFiniteMeasure (volumeMeasureOn (V r)) :=
      B.isDomain.isBoundedDomain.isFiniteMeasure_restrict_volume
    exact (H1Function.affineOnIsSobolevRegularDomain B.isDomain.isSobolevRegularDomain e).memL2.ae_eq
      (Filter.Eventually.of_forall fun y ↦ H1Function.affineOnIsSobolevRegularDomain_apply _ _ y)
  have hfmem (e : Vec d) {r : ℤ} (hr : r ≤ l - 1) : MemLp (f e) 2 (volume.restrict (V r)) :=
    (humem e hr).sub (hlinmem e r)
  have hB (e : Vec d) (he : vecNorm e = 1) :
      (∀ r ∈ Finset.Icc s (l - 1), ∃ hf : MemLp (f e) 2 (volume.restrict (V r)),
        cubeOscillation (V r) r (f e) +
          vecNorm (affineSlope (V r) (cube_isDomain x r) (hf.toLp (f e))) ≤ C' * εstar) ∧
      affineExcessScaled s (V s) (u e) ≤ C' * εstar ∧
      (C' * εstar ≤ 1 / 2 → cubeOscillation (V (s + 2)) (s + 2) (u e) ≤ 1) := by
    obtain ⟨U, hU, hsol, htrace⟩ := hrepr e
    have hUon {r : ℤ} (hr : r ≤ l - 1) :
        U.toFun =ᵐ[volume.restrict (cube x r)] u e :=
      ae_restrict_of_ae_restrict_of_subset (hsub hr) hU
    obtain ⟨hfit, hEx, hos⟩ := HB εstar hεt M ω z x l s hx hs htop hpath e he U hsol htrace
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      have hrTop := (Finset.mem_Icc.mp hr).2
      have hF : (fun y ↦ U.toFun y - vecDot e y) =ᵐ[volume.restrict (V r)] f e :=
        (hUon hrTop).mono fun y hy ↦ congrArg (· - vecDot e y) hy
      have hf := hfmem e hrTop
      have hFmem := hf.ae_eq hF.symm
      refine ⟨hf, ?_⟩
      have heq : hFmem.toLp _ = hf.toLp _ := (MemLp.toLp_eq_toLp_iff hFmem hf).2 hF
      have hFit := hfit r hr hFmem
      rw [heq, twoLevel_cubeOscillation_congr _ hF] at hFit
      exact hFit
    · change affineExcessScaled s (cube x s) (u e) ≤ _
      rw [affineExcessScaled, ← Schauder.affineExcessRaw_congr_ae (hUon (by omega : s ≤ l - 1))]
      exact hEx
    · intro hcε
      change cubeOscillation (cube x (s + 2)) (s + 2) (u e) ≤ 1
      rw [← twoLevel_cubeOscillation_congr _ (hUon (by omega : s + 2 ≤ l - 1))]
      exact hos hcε
  refine ⟨hB, ?_⟩
  let hu : ∀ e : Vec d, MemLp (u e) 2 (volume.restrict (V s)) := fun e ↦ humem e (by omega)
  have hcoeffZero : solutionZeroTrace W hW a hell 0 0 = 0 := by
    have H := Model.solutionZeroTrace_smul_add hW hell 1 0 0 0 0
    simp only [one_smul, add_zero] at H
    exact left_eq_add.1 H
  have huZero : u 0 =ᵐ[volume.restrict (V s)] 0 := by
    have hzero : u 0 =ᵐ[volume.restrict W] 0 := by
      change (fun y ↦ vecDot (0 : Vec d) y +
        DivergenceFormProcess.Form.ZeroTraceSobolev.toL2 (solutionZeroTrace W hW a hell 0 0) y)
        =ᵐ[volume.restrict W] 0
      rw [hcoeffZero, map_zero]
      simpa only [vecDot_zero_left, zero_add] using
        (Lp.coeFn_zero (α := Vec d) (E := ℝ) (p := (2 : ℝ≥0∞)) (μ := volume.restrict W))
    exact ae_restrict_of_ae_restrict_of_subset (hsub (by omega)) hzero
  have hDiff (e : Vec d) :
      (fun y ↦ u e y - u (matVecMul (0 : Mat d) e) y) =ᵐ[volume.restrict (V s)] u e := by
    have hz : matVecMul (0 : Mat d) e = 0 := Matrix.zero_mulVec _
    rw [hz]
    exact huZero.mono fun y hy ↦ by change u e y - u 0 y = u e y; rw [hy]; simp
  let hm (e : Vec d) := (hu e).ae_eq (hDiff e).symm
  obtain ⟨G, hG, _⟩ := Model.existsUnique_affineSlope_solution_sub
    hW hW (cube_isDomain x s) (hsub (by omega)) (fun _ hx ↦ hx) hell hell 0 hm
  have hG' (e : Vec d) : matVecMul G e = affineSlope (V s) (cube_isDomain x s) ((hu e).toLp _) := by
    have hGe : matVecMul G e = affineSlope (V s) (cube_isDomain x s) ((hm e).toLp _) := hG e
    exact hGe.trans (congrArg (affineSlope (V s) (cube_isDomain x s))
      ((MemLp.toLp_eq_toLp_iff (hm e) (hu e)).2 (hDiff e)))
  refine ⟨hu, G, hG', ?_⟩
  unfold matrixOperatorNorm
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg hC'.le hε.le)
  intro e he
  let ζ := WithLp.ofLp e
  have hζ : vecNorm ζ = 1 := he
  obtain ⟨hf, hfineq⟩ := (hB ζ hζ).1 s (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hℓ := hlinmem ζ s
  have hAdd : hf.toLp (f ζ) + hℓ.toLp _ = (hu ζ).toLp _ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (hf.toLp (f ζ)) (hℓ.toLp _), hf.coeFn_toLp, hℓ.coeFn_toLp,
      (hu ζ).coeFn_toLp] with y hadd hf' hℓ' hu'
    rw [hadd, Pi.add_apply, hf', hℓ', hu']
    dsimp [f]
    ring
  have hSlope := (FirstOrder.osa_isLinearMap_affineSlope (cube_isDomain x s)).map_add
    (hf.toLp (f ζ)) (hℓ.toLp _)
  rw [hAdd, ← hG' ζ, FirstOrder.osa_affineSlope_vecDot (cube_isDomain x s) ζ hℓ] at hSlope
  change vecNorm (matVecMul (G - 1) ζ) ≤ _
  have heq : matVecMul (G - 1) ζ = affineSlope (V s) (cube_isDomain x s) (hf.toLp (f ζ)) := by
    change (G - 1).mulVec ζ = _
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    change matVecMul G ζ - ζ = _
    rw [hSlope, add_sub_cancel_right]
  rw [heq]
  have hOsc0 : 0 ≤ cubeOscillation (V s) s (f ζ) :=
    mul_nonneg (zpow_nonneg (by norm_num) _) (normalizedL2On_nonneg _ _)
  linarith only [hfineq, hOsc0]

end QuenchedIntermittency.Bridge.B2B
