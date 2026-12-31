module

public import SpontaneousStochasticity.Diffstat.Gradients
import SpontaneousStochasticity.Omit.BasisLocality
import SpontaneousStochasticity.Omit.MixedCutoffPairing
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! # The mixed scalar pairings of the cutoff basis fields -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad Diffstat Blocks
open scoped InnerProductSpace ENNReal

/-- The basis gradients used in the two affine expansions. -/
noncomputable abbrev omissionCutoffBasis {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d gamma cstar P) (m : ℤ) (ν : {v : ℝ // 0 < v}) (adjoint : Bool) (i : Fin d) :
    ShellSequence d → HilbertVec d :=
  let hk := retainedShellSum_cutoff_isStationarySkewField hP m
  let F := if adjoint then stationaryCorrection hP (stationarySkewField_neg hk) ν (basisVec i)
    else stationaryCorrection hP hk ν (basisVec i)
  fun ω => HilbertVec.ofVec (basisVec i) + F ω

/-- The products of the forward and adjoint basis fields are integrable. -/
theorem omission_cutoff_basis_pair_integrable {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (ν : {v : ℝ // 0 < v}) (i j : Fin d) :
    Integrable (fun ω => ⟪omissionCutoffBasis hP m ν false i ω, omissionCutoffBasis hP m ν true j ω⟫_ℝ)
      P.toMeasure := by
  apply memLp_one_iff_integrable.mp
  apply (innerSL ℝ (E := HilbertVec d)).memLp_of_bilin (p := 2) (q := 2) 1
  · exact ((memLp_const _ : MemLp (fun _ : ShellSequence d => HilbertVec.ofVec (basisVec i)) 2
      P.toMeasure)).add (Lp.memLp _)
  · exact ((memLp_const _ : MemLp (fun _ : ShellSequence d => HilbertVec.ofVec (basisVec j)) 2
      P.toMeasure)).add (Lp.memLp _)

/-- The mixed stationary scalar pairing identifies the diagonal and
vanishes on pairs of distinct basis directions. -/
theorem exists_omission_cutoff_basis_pairs (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (m : ℤ) (ν : {v : ℝ // 0 < v}) (i j : Fin d),
        let S (v : ℝ) := if hv : 0 < v then (effectiveDiffusivity P hP m ⟨v, hv⟩ : ℝ) else 0
        (∫ ω, ⟪omissionCutoffBasis hP m ν false i ω, omissionCutoffBasis hP m ν true j ω⟫_ℝ
          ∂P.toMeasure) = if i = j then deriv S ν else 0 := by
  obtain ⟨g, hg, hg32, hpairs⟩ := exists_omission_mixed_cutoff_pairing d cstar hcstar
  refine ⟨g, hg, hg32, ?_⟩
  intro γ hγ hsmall P hP m ν i j S
  have H := hpairs γ hγ hsmall P hP m ν (basisVec i) (basisVec j) (vecNormSq_basisVec _) (vecNormSq_basisVec _)
  change (∫ ω, ⟪omissionCutoffBasis hP m ν false i ω, omissionCutoffBasis hP m ν true j ω⟫_ℝ ∂P.toMeasure) =
    deriv S ν * vecDot (basisVec i) (basisVec j) at H
  rw [H, vecDot_basisVec_left, basisVec, Pi.single_apply]
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij]

end SpontaneousStochasticity.Omit
