module

public import SpontaneousStochasticity.Diffstat.Gradients
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import SpontaneousStochasticity.Diffstat.Continuity
import SpontaneousStochasticity.Diffstat.Difference
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The viscosity derivative of the effective diffusivity -/

public section

namespace SpontaneousStochasticity.Diffstat

open Homogenization MeasureTheory Grad Filter Set
open scoped ContDiff ENNReal InnerProductSpace Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem integral_fullGradient_inner (e : Vec d) (F H : ShellGradientL2 P) :
    ⟪stationaryFullGradient P e F, stationaryFullGradient P e H⟫_ℝ =
      ∫ w, ⟪HilbertVec.ofVec e + F w, HilbertVec.ofVec e + H w⟫_ℝ ∂P.toMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_stationaryFullGradient_apply e F, ae_stationaryFullGradient_apply e H]
    with w hF hH
  exact congrArg₂ (inner ℝ) hF hH

/-- At every cutoff and unit slope, the effective diffusivity is C¹ on positive
viscosities. Its derivative and the two energies use stationary gradients
of the original and transposed coefficients on the same shell probability space. -/
theorem effectiveDiffusivity_viscosity (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (e : Vec d) (he : vecNormSq e = 1) :
    let S (ν : ℝ) := if hν : 0 < ν then (effectiveDiffusivity P hP m ⟨ν, hν⟩ : ℝ) else 0
    let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
    ContDiffOn ℝ 1 S (Ioi 0) ∧
      ∀ ν : {v : ℝ // 0 < v},
        let F := stationaryCorrection hP hκ ν e
        let H := stationaryCorrection hP (stationarySkewField_neg hκ) ν e
        HasDerivAt S (∫ w, ⟪HilbertVec.ofVec e + F w, HilbertVec.ofVec e + H w⟫_ℝ ∂P.toMeasure) ν.1 ∧
          ν.1 * (∫ w, ‖HilbertVec.ofVec e + F w‖ ^ 2 ∂P.toMeasure) =
            (effectiveDiffusivity P hP m ν : ℝ) ∧
          ν.1 * (∫ w, ‖HilbertVec.ofVec e + H w‖ ^ 2 ∂P.toMeasure) =
            (effectiveDiffusivity P hP m ν : ℝ) := by
  intro S hκ
  let G (ν : {v : ℝ // 0 < v}) := stationaryFullGradient P e (stationaryCorrection hP hκ ν e)
  let H (ν : {v : ℝ // 0 < v}) :=
    stationaryFullGradient P e (stationaryCorrection hP (stationarySkewField_neg hκ) ν e)
  have hG : Continuous G := stationaryFullGradient_viscosity_continuous hP hκ e
  have hH : Continuous H :=
    stationaryFullGradient_viscosity_continuous hP (stationarySkewField_neg hκ) e
  have hD (ν : ℝ) (hν : 0 < ν) : HasDerivAt S ⟪G ⟨ν, hν⟩, H ⟨ν, hν⟩⟫_ℝ ν := by
    apply hasDerivAt_iff_tendsto_slope.2
    let D (x : ℝ) := if hx : 0 < x then ⟪G ⟨x, hx⟩, H ⟨ν, hν⟩⟫_ℝ else 0
    have hc : ContinuousOn D (Ioi 0) := by
      rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun x : {v : ℝ // 0 < v} => D x.1)
      have hd : (fun x : {v : ℝ // 0 < v} => D x.1) = fun x => ⟪G x, H ⟨ν, hν⟩⟫_ℝ :=
        funext fun x => dite_eq_left x.property
      rw [hd]
      exact hG.inner continuous_const
    have hAt := (hc ν hν).continuousAt (isOpen_Ioi.mem_nhds hν)
    have hsub : Tendsto D (𝓝[≠] ν) (𝓝 ⟪G ⟨ν, hν⟩, H ⟨ν, hν⟩⟫_ℝ) := by
      simpa only [D, dite_eq_left hν] using hAt.tendsto.mono_left nhdsWithin_le_nhds
    have hpos : ∀ᶠ x in 𝓝[≠] ν, 0 < x :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hν)
    apply hsub.congr'
    filter_upwards [hpos, self_mem_nhdsWithin] with x hx hne
    have hxn : x - ν ≠ 0 := sub_ne_zero.mpr (fun hh => hne (Set.mem_singleton_iff.mpr hh))
    change (if h : 0 < x then ⟪G ⟨x, h⟩, H ⟨ν, hν⟩⟫_ℝ else 0) = slope S ν x
    rw [dite_eq_left hx, slope_def_field]
    dsimp only [S]
    rw [dite_eq_left hx, dite_eq_left hν, effectiveDiffusivity_sub_eq hP m e he,
      mul_div_cancel_left₀ _ hxn]
  refine ⟨?_, fun ν => ?_⟩
  · rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun ν hν => (hD ν hν).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero, continuousOn_iff_continuous_domRestrict]
    change Continuous (fun ν : {v : ℝ // 0 < v} => deriv S ν.1)
    have hd : (fun ν : {v : ℝ // 0 < v} => deriv S ν.1) = fun ν => ⟪G ν, H ν⟫_ℝ :=
      funext fun ν => (hD ν ν.property).deriv
    rw [hd]
    exact hG.inner hH
  · have h := hD ν.1 ν.2
    change HasDerivAt S
      ⟪stationaryFullGradient P e (stationaryCorrection hP hκ ν e),
        stationaryFullGradient P e (stationaryCorrection hP (stationarySkewField_neg hκ) ν e)⟫_ℝ
      ν.1 at h
    rw [integral_fullGradient_inner] at h
    exact ⟨h, (cutoff_stationary_flux_energy hP m ν e he).2.2⟩

/-- The derivative and both energy identities at a specified positive viscosity. -/
theorem effectiveDiffusivity_hasDerivAt_energy (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (ν : {v : ℝ // 0 < v}) (e : Vec d) (he : vecNormSq e = 1) :
    let S (v : ℝ) := if hv : 0 < v then (effectiveDiffusivity P hP m ⟨v, hv⟩ : ℝ) else 0
    let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
    let F := stationaryCorrection hP hκ ν e
    let H := stationaryCorrection hP (stationarySkewField_neg hκ) ν e
    HasDerivAt S (∫ w, ⟪HilbertVec.ofVec e + F w, HilbertVec.ofVec e + H w⟫_ℝ ∂P.toMeasure) ν.1 ∧
      ν.1 * (∫ w, ‖HilbertVec.ofVec e + F w‖ ^ 2 ∂P.toMeasure) =
        (effectiveDiffusivity P hP m ν : ℝ) ∧
      ν.1 * (∫ w, ‖HilbertVec.ofVec e + H w‖ ^ 2 ∂P.toMeasure) =
        (effectiveDiffusivity P hP m ν : ℝ) :=
  (effectiveDiffusivity_viscosity hP m e he).2 ν

end SpontaneousStochasticity.Diffstat
