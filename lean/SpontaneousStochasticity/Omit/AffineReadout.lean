module

public import SpontaneousStochasticity.Omit.AffineGradient
public import SpontaneousStochasticity.Omit.PairingAverages
public import SpontaneousStochasticity.Interfaces.Compare
import SpontaneousStochasticity.Omit.AffineMainTerm
import Mathlib.MeasureTheory.Integral.Prod

/-! # The expected affine term on the two prescribed windows -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad Blocks Diffstat
open Algsuperdiff.Section4.Support Interfaces.Compare Interfaces.Energy
open scoped ENNReal InnerProductSpace

/-- The factorized affine term for actual box slopes. The weighting
window and the averaging window may have different scales. -/
theorem exists_omission_affine_readout (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (m h h₀ n b : ℤ) (ν : {v : ℝ // 0 < v}), 0 ≤ h₀ →
      ∀ (e : Vec d) (G H : ShellGradientL2 P),
        (∃ f, @Measurable _ _ (comparisonUpperSigma d m h h₀) _ f ∧
          f =ᵐ[P.toMeasure] fun ω => HilbertVec.ofVec e + G ω) →
        (∃ f, @Measurable _ _ (comparisonUpperSigma d m h h₀) _ f ∧
          f =ᵐ[P.toMeasure] fun ω => HilbertVec.ofVec e + H ω) →
      ∀ (χ : Vec d → ℝ), Measurable χ → (∃ C : ℝ, ∀ x, ‖χ x‖ ≤ C) →
      let S (v : ℝ) := if hv : 0 < v then (effectiveDiffusivity P hP m ⟨v, hv⟩ : ℝ) else 0
      let Fᵢ := fun adjoint (i : Fin d) => stationaryCorrection hP
        (omission_signed_stationary_skew (retainedShellSum_cutoff_isStationarySkewField hP m) adjoint)
        ν (basisVec i)
      let p := fun ω => (HilbertVec.ofVec e + omissionBoxAverage hP b G ω).toVec
      let q := fun ω => (HilbertVec.ofVec e + omissionBoxAverage hP b H ω).toVec
      let U := openCube (0 : Vec d) ((3 : ℝ) ^ n)
      let f := fun ω => ν.1 * volumeAverage U (fun x => χ x * vecDot
        (omissionAffineGradient p (Fᵢ false) ω x) (omissionAffineGradient q (Fᵢ true) ω x))
      Integrable f P.toMeasure ∧
        (∫ ω, f ω ∂P.toMeasure) =
          volumeAverage U χ * (ν.1 * deriv S ν) *
            ⟪stationaryFullGradient P e (omissionBoxAverage hP b G),
              stationaryFullGradient P e (omissionBoxAverage hP b H)⟫_ℝ := by
  obtain ⟨γ₀, hg, hg32, Hmain⟩ := exists_omission_affine_main_term d cstar hcstar
  refine ⟨γ₀, hg, hg32, ?_⟩
  intro γ hγ hsmall P hP m h h₀ n b ν h0 e G H hG hH χ hm hb S Fᵢ p q U f
  let η := normalizedVolumeMeasureOn (openCube (0 : Vec d) ((3 : ℝ) ^ b))
  let θ := normalizedVolumeMeasureOn U
  let : IsProbabilityMeasure η := omission_normalized_cube_prob d b
  let : IsProbabilityMeasure θ := omission_normalized_cube_prob d n
  let pp := fun ω => HilbertVec.ofVec e + G ω
  let qq := fun ω => HilbertVec.ofVec e + H ω
  have hp : MemLp pp 2 P.toMeasure := (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp G)
  have hq : MemLp qq 2 P.toMeasure := (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp H)
  let pAvg ω := (∫ y, shellRealization pp ω y ∂η).toVec
  let qAvg ω := (∫ y, shellRealization qq ω y ∂η).toVec
  let ff := fun ω x => χ x * vecDot
    (∑ i, pAvg ω i • (shellRealization (omissionCutoffBasis hP m ν false i) ω x).toVec)
    (∑ i, qAvg ω i • (shellRealization (omissionCutoffBasis hP m ν true i) ω x).toVec)
  have HA := Hmain γ hγ hsmall P hP m h h₀ ν h0 η θ pp qq hp hq hG hH χ hm hb
  have hpa : pAvg =ᵐ[P.toMeasure] p :=
    (omission_full_slope_integral_ae hP b e G).mono fun _ h => congrArg HilbertVec.toVec h
  have hqa : qAvg =ᵐ[P.toMeasure] q :=
    (omission_full_slope_integral_ae hP b e H).mono fun _ h => congrArg HilbertVec.toVec h
  have hBasis (adjoint : Bool) (i : Fin d) (ω : ShellSequence d) (x : Vec d) :
      (shellRealization (omissionCutoffBasis hP m ν adjoint i) ω x).toVec =
      blockGradientRealization (basisVec i) (Fᵢ adjoint i) ω x := by
    have H := omission_signed_correction_eq hP (retainedShellSum_cutoff_isStationarySkewField hP m)
      ν (basisVec i) adjoint
    cases adjoint
    · simp only [Fᵢ, Bool.false_eq_true, ite_false] at H ⊢
      rw [H]
      rfl
    · simp only [Fᵢ, ite_true] at H ⊢
      rw [H]
      rfl
  have hfa : (fun ω => ν.1 * ∫ x, ff ω x ∂θ) =ᵐ[P.toMeasure] f := by
    filter_upwards [hpa, hqa] with ω hp' hq'
    rw [omission_integral_window_eq]
    apply congrArg (fun z : ℝ => ν.1 * z)
    apply congrArg (volumeAverage U)
    funext x
    simp only [ff, hp', hq', hBasis, omissionAffineGradient]
  have hi : Integrable (fun ω => ν.1 * ∫ x, ff ω x ∂θ) P.toMeasure := HA.1.integral_prod_left.const_mul _
  refine ⟨hi.congr hfa, ?_⟩
  rw [← integral_congr_ae hfa, integral_const_mul]
  change ν.1 * (∫ ω, ∫ x, ff ω x ∂θ ∂P.toMeasure) = _
  rw [HA.2, omission_integral_window_eq]
  have he : (∫ ω, vecDot (pAvg ω) (qAvg ω) ∂P.toMeasure) =
      (∫ ω, vecDot (p ω) (q ω) ∂P.toMeasure) := by
    apply integral_congr_ae
    filter_upwards [hpa, hqa] with ω hp' hq'
    exact congrArg₂ vecDot hp' hq'
  rw [he, omission_box_slope_inner hP b e G H]
  ring

end SpontaneousStochasticity.Omit
