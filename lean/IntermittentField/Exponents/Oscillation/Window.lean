module

public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Exports.ABKInputsP3
public import IntermittentField.Inviscid.PreA.Affine
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Weighted.Basic.Affine
import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.Weighted.Defs.Continuity
import AnomalousScaling.Weighted.Defs.Homogeneity
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Pullback.Solution
import IntermittentField.Exponents.Maximal.Homogeneity

/-!
# The window moment of the restriction of `u^ν_0[ξ]` (08:162-163, Step 1 of Lemma 8.5)

For a window `w = (Id, x, s)` with `W_w ⊆ □_0`, the restriction of the solution `u^ν_0[ξ]` to `W_w` solves the equation
with `a_0`, and its normalized oscillation is at most `3^{-s} √d |ξ|` by the maximum principle; so (M1) bounds the cell moment
of the averaged gradient `∇F(□_0, ξ, 0; a_0)` by the maximal observable.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.Weighted
  AnomalousScaling.Root
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
  Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- The maximum principle bounds the normalized oscillation of `u^ν_0[ξ]` on a subcube of `□_0`. -/
theorem exosc_osc_le {ν : {v : ℝ // 0 < v}} {ω : ℤ → ShellField d} {ξ : Vec d} {W : Set (Vec d)} {s : ℤ}
    (hW : IsOpen W ∧ Bornology.IsBounded W ∧ W.Nonempty) (hsub : W ⊆ cube 0 0) {u : Vec d → ℝ}
    (hu : u =ᵐ[volume.restrict (cube 0 0)] TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0)
      (coeffField ν.1 0 ω) (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0) :
    cubeOscillation W s u ≤ (3 : ℝ) ^ (-s) * (Real.sqrt d * vecNorm ξ) := by
  set D := cube (0 : Vec d) 0
  set f := TwoLevel.solutionFun D (cube_isDomain 0 0) (coeffField ν.1 0 ω)
    (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0 with hf
  obtain ⟨hmem, hlp⟩ := ivpre_maxPrinciple ν ω ξ
  set B : ℝ := 1 / 2 * Real.sqrt d * vecNorm ξ with hB
  have hB0 : 0 ≤ B := mul_nonneg (by positivity) (vecNorm_nonneg _)
  have hbD : ∀ᵐ x ∂volume.restrict D, |f x| ≤ B := by
    have hl : eLpNorm f ⊤ (volume.restrict D) ≤ ENNReal.ofReal B := by
      rw [← ofReal_lpNorm hmem]
      exact ENNReal.ofReal_le_ofReal hlp
    filter_upwards [enorm_ae_le_eLpNormEssSup f (volume.restrict D)] with x hx
    have := hx.trans (eLpNormEssSup_le_eLpNorm_top.trans hl)
    rwa [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hB0] at this
  have hbW : ∀ᵐ x ∂volume.restrict W, |u x| ≤ B := by
    have h1 : ∀ᵐ x ∂volume.restrict W, |f x| ≤ B :=
      ae_restrict_of_ae_restrict_of_subset hsub hbD
    have h2 : u =ᵐ[volume.restrict W] f := ae_restrict_of_ae_restrict_of_subset hsub hu
    filter_upwards [h1, h2] with x h1 h2
    rwa [h2]
  have hfin : volume W < ⊤ := hW.2.1.measure_lt_top
  have : IsFiniteMeasure (volume.restrict W) := ⟨by simpa using hfin⟩
  have hvol : 0 < (volume W).toReal :=
    ENNReal.toReal_pos (hW.1.measure_pos volume hW.2.2).ne' hfin.ne
  have hmu : MemLp u ⊤ (volume.restrict W) := by
    refine MemLp.of_bound ?_ B (by filter_upwards [hbW] with x hx using by simpa using hx)
    exact (hmem.aestronglyMeasurable.mono_set hsub).congr
      (ae_restrict_of_ae_restrict_of_subset hsub hu.symm)
  have hint : IntegrableOn u W := hmu.integrable le_top
  have hint2 : IntegrableOn (fun x ↦ u x ^ 2) W :=
    (hmu.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)).integrable_sq
  have hsq : ∀ {g : Vec d → ℝ} {M : ℝ}, 0 ≤ M → (∀ᵐ x ∂volume.restrict W, g x ^ 2 ≤ M ^ 2) →
      IntegrableOn (fun x ↦ g x ^ 2) W → volumeAverage W (fun x ↦ g x ^ 2) ≤ M ^ 2 := by
    intro g M hM hg hgi
    rw [volumeAverage]
    have : ∫ x in W, g x ^ 2 ≤ ∫ _ in W, M ^ 2 := integral_mono_ae hgi (integrable_const _) hg
    rw [setIntegral_const, measureReal_def, smul_eq_mul] at this
    exact (mul_le_mul_of_nonneg_left this (inv_nonneg.2 hvol.le)).trans_eq
      (inv_mul_cancel_left₀ hvol.ne' _)
  have havg : |volumeAverage W u| ≤ B := by
    rw [volumeAverage, abs_mul, abs_inv, abs_of_pos hvol, inv_mul_le_iff₀ hvol]
    calc |∫ x in W, u x| ≤ ∫ x in W, |u x| := by
          simpa using abs_integral_le_integral_abs (f := u) (μ := volume.restrict W)
      _ ≤ ∫ _ in W, B := integral_mono_ae hint.abs (integrable_const _) hbW
      _ = _ := by rw [setIntegral_const, measureReal_def, smul_eq_mul, mul_comm]
  have h1 : normalizedL2On W (fun x ↦ u x - volumeAverage W u) ≤ 2 * B := by
    refine normalizedL2On_le_of_sq_le (by positivity) (hsq (by positivity) ?_ ?_)
    · filter_upwards [hbW] with x hx
      have := abs_sub (u x) (volumeAverage W u)
      have h3 : |u x - volumeAverage W u| ≤ 2 * B := by linarith
      nlinarith [sq_abs (u x - volumeAverage W u), abs_nonneg (u x - volumeAverage W u)]
    · have : IntegrableOn (fun x ↦ (u x - volumeAverage W u) ^ 2) W :=
        ((hmu.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)).sub (memLp_const _)).integrable_sq
      exact this
  have hs : 0 ≤ (3 : ℝ) ^ (-s) := zpow_nonneg (by norm_num) _
  calc cubeOscillation W s u ≤ (3 : ℝ) ^ (-s) * (2 * B) := mul_le_mul_of_nonneg_left h1 hs
    _ = _ := by rw [hB]; ring

/-- (M1) for the restriction of `u^ν_0[ξ]` to a window `w = (Id, x, s)` with `W_w ⊆ □_0`: the cell moment of the averaged
gradient `∇F(□_0, ξ, 0; a_0)` is at most `(3^{-s} √d |ξ|)^p` times the flat observable with top `0`. -/
theorem exosc_window_moment (M : ABKModel d) (Cδ : ℝ) {n : ℤ} {w : Window d}
    (hsub : w.carrier ⊆ cube 0 0) (hn : n + 2 ≤ w.scale) (hs : w.scale ≤ 0) {e' : Vec d} (he' : e' ≠ 0)
    {p : ℝ} (hp : 0 < p) (ω : ℤ → ShellField d) (ξ : Vec d) :
    ENNReal.ofReal (windowCellMoment n e' p w (solutionGrad (cube 0 0) (cube_isDomain 0 0)
        (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0)) ≤
      ENNReal.ofReal (((3 : ℝ) ^ (-w.scale) * (Real.sqrt d * vecNorm ξ)) ^ p) *
        flatObservable (sigmaBar M) Cδ M.nu n e' p 0 w ω := by
  set D := cube (0 : Vec d) 0 with hD
  set a := coeffField M.nu 0 ω with ha
  have hell := coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1
  have hconv : IsOpenBoundedConvexDomain D := by
    have := isOpenBoundedConvexDomain_rotCube (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) (0 : Vec d) 0
    rwa [compare_rotCube_one] at this
  obtain ⟨u, -, hfun, hgrad, hu⟩ := exists_h1_of_isWeakSolution hconv
    ((eq_solution_iff D (cube_isDomain 0 0) a hell ξ 0 _).1 rfl)
  have hdom := isDomain_window w
  have hu' : IsDivFormWeakSolutionOn a D u (fun _ ↦ 0) := by
    refine fun φ ↦ (hu φ).trans ?_
    refine congrArg Neg.neg (integral_congr_ae ?_)
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict D)] with x hx
    rw [hx, Pi.zero_apply]
  have hres := Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict hdom.1 hsub hu'
  have hM1 := exmax_M1 M Cδ (l' := 0) (top := 0) (w := w) hn hs le_rfl he' hp ω (u.restrict hdom.1 hsub) hres
  have hosc := exosc_osc_le (ν := ⟨M.nu, M.nu_pos⟩) (ω := ω) (ξ := ξ) hdom hsub (s := w.scale)
    (u := u.toFun) hfun
  have hosc0 : 0 ≤ cubeOscillation w.carrier w.scale u.toFun := by
    unfold cubeOscillation
    exact mul_nonneg (zpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)
  rw [← windowCellMoment_congr_ae hn e' p
    (show u.grad =ᵐ[volume.restrict w.carrier] solutionGrad D (cube_isDomain 0 0) a hell ξ 0 from
      ae_restrict_of_ae_restrict_of_subset hsub hgrad)]
  refine hM1.trans (mul_le_mul' ?_ le_rfl)
  rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (zpow_nonneg (by norm_num) _)
    (mul_nonneg (Real.sqrt_nonneg _) (vecNorm_nonneg _))) hp.le]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hosc) hp.le

end IntermittentField
