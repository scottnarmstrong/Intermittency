module

public import SpontaneousStochasticity.Omit.AdjointAverage
public import SpontaneousStochasticity.Compare.Corrector
import SpontaneousStochasticity.Compare.ClassAdmission

/-! # The adjoint clipped comparison on the same shell space -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Blocks CoarseObservables Compare Diffstat Grad
open scoped ENNReal

private theorem omission_clipped_reflect {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d gamma cstar P) (ν : {v : ℝ // 0 < v}) (m h h₀ : ℤ)
    (hd : 2 ≤ d) (ψ : ℝ → ℝ) (ω : ShellSequence d) (x : Vec d) :
    clippedUpperBlock P hP ν m h h₀ hd ψ (ShellField.negateSequence ω) x =
      -clippedUpperBlock P hP ν m h h₀ hd ψ ω x := by
  have he : finiteShellIncrement (ShellField.negateSequence ω) (m + h₀) (m + h) x =
      -finiteShellIncrement ω (m + h₀) (m + h) x := by
    simp only [finiteShellIncrement_apply, shellReg, ShellField.forgetShell_apply,
      ShellField.negateSequence_apply, ShellField.negate_apply, Finset.sum_neg_distrib]
  simp only [clippedUpperBlock, normalizedUpperBlock, he, smul_neg, comparisonClip,
    matrixFrobeniusNorm, matrixFrobeniusNormSq, Matrix.neg_apply, neg_sq]

/-- Reflection transports the comparison gradient with positive sign to
the gradient with negative sign at the same reference diffusivity. -/
theorem omission_clipped_adjoint_by_reflection {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (ν : {v : ℝ // 0 < v}) (m h h₀ : ℤ) (hh : h₀ < h) (hd : 2 ≤ d)
    {ψ : ℝ → ℝ} (hc : Continuous ψ) (hp : ∀ t ≥ 0, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hz : ∀ t ≥ 1, ψ t = 0) (e : Vec d) :
    (comparisonCorrector hP ν m h h₀ hd hc hp hz (-1) (by simp) e :
        ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure]
      comparisonCorrector hP ν m h h₀ hd hc hp hz 1 (by simp) e ∘ ShellField.negateSequence := by
  let σ := effectiveDiffusivity P hP m ν
  let κ := clippedUpperBlock P hP ν m h h₀ hd ψ
  let hk := clippedUpperBlock_isStationarySkewField hP ν m h h₀ hh hd hc hp hz σ.1
  have hneg (ω : ShellSequence d) : σ.1 • κ (ShellField.negateSequence ω) 0 = -(σ.1 • κ ω 0) := by
    dsimp only [κ]
    rw [omission_clipped_reflect hP ν m h h₀ hd ψ, smul_neg]
  have hR := omission_adjoint_by_reflection hP hk hneg σ e
  have hF := comparisonCorrector_isShellStationaryGradient hP ν m h h₀ hd hc hp hz 1 (by simp) e
  have hH := comparisonCorrector_isShellStationaryGradient hP ν m h h₀ hd hc hp hz (-1) (by simp) e
  dsimp only at hF hH
  rw [mul_one] at hF
  simp only [mul_neg, mul_one, neg_smul] at hH
  have hin := (existsUnique_stationaryCorrection hP hk σ e).unique hF
    (stationaryCorrection_spec hP hk σ e)
  have hout := (existsUnique_stationaryCorrection hP (stationarySkewField_neg hk) σ e).unique hH
    (stationaryCorrection_spec hP (stationarySkewField_neg hk) σ e)
  rwa [← hin, ← hout] at hR

/-- The neutral-to-clipped order-eight errors have the same size in both
orientations. The statement also applies to every other moment order. -/
theorem omission_clipped_box_adjoint_moment {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (ν : {v : ℝ // 0 < v}) (m h h₀ n : ℤ) (hh : h₀ < h) (hd : 2 ≤ d)
    (e : Vec d) (p : ℝ≥0∞)
    {ψ : ℝ → ℝ} (hc : Continuous ψ) (hp : ∀ t ≥ 0, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hz : ∀ t ≥ 1, ψ t = 0) {ρ : ℝ}
    (hk : IsStationarySkewField P
      (fun ω x => retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ ω x) ρ) :
    let F := stationaryCorrection hP hk ν e
    let H := stationaryCorrection hP (stationarySkewField_neg hk) ν e
    let Ft := comparisonCorrector hP ν m h h₀ hd hc hp hz 1 (by simp) e
    let Ht := comparisonCorrector hP ν m h h₀ hd hc hp hz (-1) (by simp) e
    eLpNorm (fun ω => omissionBoxAverage hP n H ω - Ht ω) p P.toMeasure =
      eLpNorm (fun ω => omissionBoxAverage hP n F ω - Ft ω) p P.toMeasure := by
  intro F H Ft Ht
  have hB := omission_reflect_box_average_ae hP n F H
    (omission_adjoint_by_reflection hP hk (fun ω => omission_retained_negation _ _ _ ω 0) ν e)
  have hC := omission_clipped_adjoint_by_reflection hP ν m h h₀ hh hd hc hp hz e
  have he := hB.sub hC
  refine (eLpNorm_congr_ae he).trans ?_
  exact eLpNorm_comp_measurePreserving
    ((Lp.stronglyMeasurable (omissionBoxAverage hP n F)).sub (Lp.stronglyMeasurable Ft)).aestronglyMeasurable
    (Shell.measurePreserving_negate hP)

end SpontaneousStochasticity.Omit
