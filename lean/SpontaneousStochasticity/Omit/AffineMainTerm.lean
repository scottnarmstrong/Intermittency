module

public import SpontaneousStochasticity.Omit.BandIndependence
public import SpontaneousStochasticity.Omit.AffineFields
import SpontaneousStochasticity.Omit.BasisLocality
import SpontaneousStochasticity.Omit.AffineWindow
import SpontaneousStochasticity.Omit.SlopeMoments
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! # The factored affine term in the omission pairing -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory Grad Diffstat Blocks
open scoped InnerProductSpace

/-- The expected test-weighted affine pairing, with the actual base cutoff
basis fields, is the scalar cutoff derivative times the dot product of
the upper-band box slopes. The spatial probability measure in the
factorization can be the normalized volume of the expansion cube. -/
theorem exists_omission_affine_main_term (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (m h h₀ : ℤ) (ν : {v : ℝ // 0 < v}), 0 ≤ h₀ →
      ∀ (η θ : Measure (Vec d)) [IsProbabilityMeasure η] [IsProbabilityMeasure θ]
        (p q : ShellSequence d → HilbertVec d), MemLp p 2 P.toMeasure → MemLp q 2 P.toMeasure →
        (∃ f, @Measurable _ _ (Interfaces.Compare.comparisonUpperSigma d m h h₀) _ f ∧ f =ᵐ[P.toMeasure] p) →
        (∃ f, @Measurable _ _ (Interfaces.Compare.comparisonUpperSigma d m h h₀) _ f ∧ f =ᵐ[P.toMeasure] q) →
      ∀ (χ : Vec d → ℝ), Measurable χ → (∃ C : ℝ, ∀ x, ‖χ x‖ ≤ C) →
      let S (v : ℝ) := if hv : 0 < v then (effectiveDiffusivity P hP m ⟨v, hv⟩ : ℝ) else 0
      let pAvg (ω : ShellSequence d) := (∫ y, shellRealization p ω y ∂η).toVec
      let qAvg (ω : ShellSequence d) := (∫ y, shellRealization q ω y ∂η).toVec
      let u := omissionCutoffBasis hP m ν false
      let v := omissionCutoffBasis hP m ν true
      let f ω x := χ x * vecDot
        (∑ i, pAvg ω i • (shellRealization (u i) ω x).toVec)
        (∑ i, qAvg ω i • (shellRealization (v i) ω x).toVec)
      Integrable (Function.uncurry f) (P.toMeasure.prod θ) ∧
        (∫ ω, ∫ x, f ω x ∂θ ∂P.toMeasure) =
          (∫ x, χ x ∂θ) * deriv S ν * ∫ ω, vecDot (pAvg ω) (qAvg ω) ∂P.toMeasure := by
  obtain ⟨g, hg, hg32, hpairs⟩ := exists_omission_cutoff_basis_pairs d cstar hcstar
  refine ⟨g, hg, hg32, ?_⟩
  intro γ hγ hsmall P hP m h h₀ ν hh₀ η θ _ _ p q hp hq hp' hq' χ hm hχ S pAvg qAvg u v f
  obtain ⟨C, hC⟩ := hχ
  have hpAvg : MemLp (fun ω => ∫ y, shellRealization p ω y ∂η) 2 P.toMeasure := by
    have H := (omission_shell_average_moment hP η (p := 2) (by norm_num)
      (by simpa only [ENNReal.ofReal_ofNat] using hp)).1
    rwa [ENNReal.ofReal_ofNat] at H
  have hqAvg : MemLp (fun ω => ∫ y, shellRealization q ω y ∂η) 2 P.toMeasure := by
    have H := (omission_shell_average_moment hP η (p := 2) (by norm_num)
      (by simpa only [ENNReal.ofReal_ofNat] using hq)).1
    rwa [ENNReal.ofReal_ofNat] at H
  have ha (i j : Fin d) : Integrable (fun ω => pAvg ω i * qAvg ω j) P.toMeasure :=
    (hpAvg.eval_piLp i).integrable_mul (hqAvg.eval_piLp j)
  have hb (i j : Fin d) : Integrable (fun ω => ⟪u i ω, v j ω⟫_ℝ) P.toMeasure :=
    omission_cutoff_basis_pair_integrable hP m ν i j
  have hscalar (i j : Fin d) : (∫ ω, ⟪u i ω, v j ω⟫_ℝ ∂P.toMeasure) =
      if i = j then deriv S ν else 0 := hpairs γ hγ hsmall P hP m ν i j
  have hind (i j : Fin d) (x : Vec d) : IndepFun (fun ω => pAvg ω i * qAvg ω j)
      (fun ω => ⟪shellRealization (u i) ω x, shellRealization (v j) ω x⟫_ℝ) P.toMeasure :=
    omission_slope_pairing_indep hP η m h h₀ hh₀ p q (u i) (v j) hp' hq'
      (omission_cutoff_gradient_locality hP ν m (basisVec i) false)
      (omission_cutoff_gradient_locality hP ν m (basisVec j) true) x i j
  exact omission_affine_window hP θ pAvg qAvg u v (deriv S ν) χ hm hC ha hb hscalar hind

end SpontaneousStochasticity.Omit
