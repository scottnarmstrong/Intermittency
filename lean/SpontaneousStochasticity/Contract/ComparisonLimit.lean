module

public import SpontaneousStochasticity.Grad.StationaryFluxResponse
public import SpontaneousStochasticity.Grad.BoundedSolve
public import SpontaneousStochasticity.Grad.EffectiveConductivity
import SpontaneousStochasticity.Grad.MeanDefect
import SpontaneousStochasticity.Contract.ComparisonLaw
import SpontaneousStochasticity.Grad.StationaryMeanFlux
import Algsuperdiff.Section3.Provider.Homogenization.RelativeLimitLoadBridge
import Homogenization.Book.MainResults
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! # The annealed conductivity of the clipped comparison field

The comparison skew is bounded. We dilate its finite-range law, apply
uniformly elliptic annealed convergence and transport the contrast back
to the original cubes. The stationary mean flux then gives its conductivity.
-/

public section

namespace SpontaneousStochasticity.Contract

open Homogenization Homogenization.Book MeasureTheory Filter Grad Blocks
open scoped Matrix.Norms.Elementwise Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
variable {κ : ShellSequence d → Vec d → Mat d} {ρ ν K : ℝ}

private theorem contraction_meanDefect_le_contrast (hP : ShellLaw d gamma cstar P)
    (hk : IsStationarySkewField P κ ρ) (hν : 0 < ν) (n : ℤ) :
    let μ := shellSkewCoeffLaw P ν hk
    2 * shellMeanDefect μ n ≤ shellAnnealedB μ n * shellAnnealedInverseStar μ n - 1 := by
  intro μ
  let s := shellEffectiveConductivity μ
  let B := shellAnnealedB μ n
  let R := shellAnnealedInverseStar μ n
  obtain ⟨hs, _, hlim⟩ := shell_effectiveConductivity_limit hP hk ν hν
  have hB : 1 ≤ B / s := (le_div_iff₀ hs).mpr (by simpa only [one_mul] using (hlim n).2)
  have hR : 1 ≤ s * R := by
    have hpos := (shell_annealed_star_positive_and_le_B hP hk ν hν n).1
    have h := (div_le_iff₀ hpos).mp (show 1 / R ≤ s from (one_div R).trans_le (hlim n).1)
    simpa only [div_mul_cancel₀ _ hpos.ne'] using h
  have he : (B / s) * (s * R) = B * R := by
    have hs0 : s ≠ 0 := ne_of_gt hs
    field_simp
  have h := mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hR)
  change 2 * ((B / s + s * R - 2) / 2) ≤ B * R - 1
  nlinarith only [h, he]

private theorem contraction_comparison_meanDefect_tendsto
    (hd : 2 ≤ d) (hP : ShellLaw d gamma cstar P)
    (hk : IsStationarySkewField P κ ρ) (hν : 0 < ν) (hK : ∀ ω x, ‖κ ω x‖ ≤ K) :
    Tendsto (shellMeanDefect (shellSkewCoeffLaw P ν hk)) atTop (𝓝 0) := by
  let : NeZero d := ⟨by omega⟩
  let μ := shellSkewCoeffLaw P ν hk
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ρ (by norm_num : (1 : ℝ) < 3)
  let k : ℤ := -(j : ℤ)
  have hr : ρ ≤ ((3 : ℝ) ^ k)⁻¹ := by
    simpa only [k, zpow_neg, inv_inv, zpow_natCast] using hj.le
  obtain ⟨hcarrier, hstruct, hUE⟩ :=
    contraction_dilated_comparison_law hP hk hν k hr K hK
  let setup : MainResults.Setup d :=
    ⟨hd, Measure.map (dilateReg k) μ, hcarrier, hstruct, ν, _, hUE⟩
  obtain ⟨C, α, _, hα, hcontrast⟩ := MainResults.annealedConvergence_uniformEllipticity setup
  let l (n : ℕ) : ℤ := ((setup.annealedEntryScale C + n : ℕ) : ℤ) - k
  have hcontrast' (n : ℕ) :
      shellAnnealedB μ (l n) * shellAnnealedInverseStar μ (l n) ≤
        1 + Real.rpow 3 (-α * (n : ℝ)) := by
    let j : ℤ := ↑(setup.annealedEntryScale C + n)
    have hdil := Algsuperdiff.Section3.Provider.Homogenization.annealedBlockMatrix_map_dilateReg_cube
      (shellSkewCoeffLaw_carrier ν hν hk) k hcarrier (originCube d j)
    have hdil' : Ch04.annealedBlockMatrixAtScale setup.P j =
        Ch04.annealedBlockMatrixAtScale μ (l n) := by
      simpa only [Ch04.annealedBlockMatrixAtScale, l, j, originCube, Ch02.dilateCube,
        smul_zero, sub_eq_add_neg, add_comm] using hdil
    have hB := Ch04.RestrictionLawCarrier.annealedBAtScale_eq_barBAtScale
      setup.hP setup.hStruct j
    have hR := Ch04.RestrictionLawCarrier.annealedSigmaStarInvAtScale_eq_barSigmaStarInvAtScale
      setup.hP setup.hStruct j
    have hmB := congrArg (fun M : BlockMat d => M.upperLeft) hdil'
    have hmR := congrArg (fun M : BlockMat d => M.lowerRight) hdil'
    change Ch04.annealedBAtScale setup.P j = Ch04.annealedBAtScale μ (l n) at hmB
    change Ch04.annealedSigmaStarInvAtScale setup.P j =
      Ch04.annealedSigmaStarInvAtScale μ (l n) at hmR
    obtain ⟨hb, hr, _⟩ := shell_annealed_scalar_blocks hP hk ν hν (l n)
    rw [hb, hB] at hmB
    rw [hr, hR] at hmR
    have hbe := congrArg (fun M : Mat d => M 0 0) hmB
    have hre := congrArg (fun M : Mat d => M 0 0) hmR
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hbe hre
    rw [← hbe, ← hre]
    rw [← setup.hP.barSigmaAtScale_eq_barBAtScale setup.hStruct j]
    have H := hcontrast n
    change Ch05.thetaAtScale setup.hP setup.hStruct j ≤ _ at H
    simpa only [Ch05.thetaAtScale_eq, Ch04.RestrictionLawCarrier.thetaAtScale,
      setup.hP.barSigmaStarAtScale_eq_inv_barSigmaStarInvAtScale, inv_inv] using H
  have hbound (n : ℕ) : shellMeanDefect μ (l n) ≤ Real.rpow 3 (-α * (n : ℝ)) / 2 := by
    linarith only [contraction_meanDefect_le_contrast hP hk hν (l n), hcontrast' n]
  have hdecay : Tendsto (fun n : ℕ => Real.rpow 3 (-α * (n : ℝ)) / 2) atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_atBot_of_base_gt_one 3 (by norm_num)).comp
      ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hα)).2
        (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa only [Function.comp_apply, zero_div, Real.rpow_eq_pow] using hpow.div_const 2
  obtain ⟨hnonneg, hanti⟩ := shell_meanDefect_nonnegative_antitone hP hk ν hν
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hdecay ε hε
  refine ⟨l N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg n)]
  have he := hN N le_rfl
  have hpos : 0 ≤ Real.rpow 3 (-α * (N : ℝ)) / 2 := by
    rw [Real.rpow_eq_pow]
    positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos] at he
  exact ((hanti hn).trans (hbound N)).trans_lt he

/-- For a bounded comparison skew, the annealed conductivity agrees with the
stationary mean flux applied to the slope. -/
theorem contraction_comparison_meanFlux_eq
    (hd : 2 ≤ d) (hP : ShellLaw d gamma cstar P)
    (hk : IsStationarySkewField P κ ρ) (hν : 0 < ν) (hK : ∀ ω x, ‖κ ω x‖ ≤ K)
    (e : Vec d) (F : ShellGradientL2 P)
    (hF : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e F) :
    shellStationaryMeanFlux P ν κ e F =
      shellEffectiveConductivity (shellSkewCoeffLaw P ν hk) • HilbertVec.ofVec e :=
  shell_stationary_meanFlux_eq hP hk ν hν e F hF
    (contraction_comparison_meanDefect_tendsto hd hP hk hν hK)

end SpontaneousStochasticity.Contract
