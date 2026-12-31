module

public import MatrixChaos.Spectra.Flow
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Almost-sure uniqueness of the Radon limit of the tilt weights. -/

public section

open MeasureTheory Filter
open scoped NNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {hd : 2 ≤ d} {hv0 : 0 < energyExponent d σS2 β}
  {θ : Fin d → ℝ} {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- Two tilt limits have the same continuous compactly supported test integrals almost surely. -/
theorem isTiltLimit_ae_unique {σ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hσ : IsTiltLimit hX β hd hv0 θ Ξ σ) :
    ∀ σ', IsTiltLimit hX β hd hv0 θ Ξ σ' → σ' =ᵐ[P] σ := by
  intro σ' hσ'
  obtain ⟨_, _, _, _, _, ⟨E', hE'⟩, _, hfin, hlim⟩ := hσ
  obtain ⟨_, _, _, _, _, _, _, hfin', hlim'⟩ := hσ'
  filter_upwards [(hlim E' hE').2, (hlim' E' hE').2] with ω hω hω'
  let := hfin ω
  let := hfin' ω
  exact Measure.ext_of_integral_eq_on_compactlySupported fun f =>
    tendsto_nhds_unique (hω' f f.continuous f.hasCompactSupport)
      (hω f f.continuous f.hasCompactSupport)

end MatrixChaos.Spectra
