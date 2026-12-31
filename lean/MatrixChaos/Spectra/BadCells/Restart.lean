module

public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Spectra.RootedBands.RootPath
import MatrixChaos.Spectra.BadCells.Grid
import MatrixChaos.Spectra.BadCells.Past
import MatrixChaos.Spectra.Moments.Cube
import MatrixChaos.Spectra.Tilt.Main

/-! # The restarted tilted measures and their conditional moments (`12-spectra.tex:141`)

The parts of Lemma 12.5 used for the fine bands: the restart of `σ_{θ,Ξ}` at a band `n`, with the
conditional positive and inverse moments of the normalized fresh mass of a cube of side
`r ≤ e^{-n}`, uniformly over a compact set of tilts and over the frame fields. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

universe uLaw

variable {d : ℕ}

private theorem lintegral_normalized_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {s C e : ℝ} (hs : 0 < s) (hC : 0 < C)
    {a : EuclideanSpace ℝ (Fin d)} {r : ℝ} {hr : 0 < r}
    (h : ∫⁻ ω, τ ω (closedCube a r hr) ^ s ∂P ≤ ENNReal.ofReal (C * (r ^ d) ^ s * r ^ e)) :
    ∫⁻ ω, (τ ω (closedCube a r hr) / volume (closedCube a r hr)) ^ s ∂P ≤
      ENNReal.ofReal (C * r ^ e) := by
  have hpow : 0 < (r ^ d) ^ s := by positivity
  have he (ω : Ω) : (τ ω (closedCube a r hr) / volume (closedCube a r hr)) ^ s =
      τ ω (closedCube a r hr) ^ s * ENNReal.ofReal ((r ^ d) ^ s)⁻¹ := by
    rw [energyLimit_closedCube_volume, ENNReal.div_rpow_of_nonneg _ _ hs.le, div_eq_mul_inv,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le, ENNReal.ofReal_inv_of_pos hpow]
  simp only [he]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_left h _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- The restart data of the tilted measures of Lemma 12.5 at a band `n`, with the positive and the
inverse moments of the normalized fresh mass of a cube conditionally on the past. -/
theorem exists_restart_cube_moments (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ} (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hβ : β ≠ 0) (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hv0 : 0 < energyExponent d σS2 β)
    (hv : energyExponent d σS2 β < 2 * d) {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2)
    {Θ : Set (Fin d → ℝ)} (hΘ : IsCompact Θ)
    (hΘD : ∀ θ ∈ Θ, ∃ hθ : θ ∈ sumZero d, s * qrRate d hd (energyExponent d σS2 β) hv0
      (tiltPoint d hd (energyExponent d σS2 β) θ hθ) < d) :
    ∃ C : ℝ, 0 < C ∧ ∃ Cp : ℝ, 0 < Cp ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
      ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hX : IsSepNoise P X σS2 σΩ2 k₀)
        (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hE' : IsSmoothContVersion hX β E') (θ : Fin d → ℝ) (_ : θ ∈ Θ) (hθ : θ ∈ sumZero d)
        (Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (hΞm : Measurable Ξ)
        (hΞ : ∀ x, Ξ x ∈ orthogonalGroup (Fin d) ℝ),
      let I := qrRate d hd (energyExponent d σS2 β) hv0
        (tiltPoint d hd (energyExponent d σS2 β) θ hθ)
      (∃ σ, IsTiltLimit hX β hd hv0 θ Ξ σ) ∧
      ∀ σ : Ω → Measure (EuclideanSpace ℝ (Fin d)), IsTiltLimit hX β hd hv0 θ Ξ σ →
        (∀ A, MeasurableSet A → AEMeasurable (fun ω => σ ω A) P ∧ ∫⁻ ω, σ ω A ∂P = volume A) ∧
        (∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r), r ≤ 1 →
          ∫⁻ ω, σ ω (closedCube a r hr) ^ s ∂P ≤
            ENNReal.ofReal (C * (r ^ d) ^ s * r ^ (-(s ^ 2 - s) * I))) ∧
        ∀ n : ℕ, ∃ σn : Ω → Measure (EuclideanSpace ℝ (Fin d)), AEMeasurable σn P ∧
          (∀ᵐ ω ∂P, IsLocallyFiniteMeasure (σn ω)) ∧
          (∀ B : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet B → ∀ A : Set Ω,
            MeasurableSet[bandPast hX n] A → ∫⁻ ω in A, σn ω B ∂P = P A * volume B) ∧
          (∀ᵐ ω ∂P, σ ω = (σn ω).withDensity fun x => ENNReal.ofReal
            (tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ n ω x
              (detOneFlow_mul_frame_det_ne_zero hE' hΞ n ω x))) ∧
          ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r), Real.exp n * r ≤ 1 →
          ∀ A : Set Ω, MeasurableSet[bandPast hX n] A →
            ∫⁻ ω in A, (σn ω (closedCube a r hr) / volume (closedCube a r hr)) ^ s ∂P ≤
              ENNReal.ofReal (C * (Real.exp n * r) ^ (-((s ^ 2 - s) * I))) * P A ∧
            ∫⁻ ω in A, (σn ω (closedCube a r hr) / volume (closedCube a r hr))⁻¹ ∂P ≤
              ENNReal.ofReal (Cp * (1 + (Real.exp n * r) ^ (-Cp))) * P A := by
  obtain ⟨⟨C, hC, h⟩, hinv⟩ := tilt_measures.{uLaw} hd hS hΩ hβ k₀ hv hs1 hs2 hΘ hΘD
  obtain ⟨Cp, hCp, hinv⟩ := hinv 1 one_pos
  refine ⟨C, hC, Cp, hCp, ?_⟩
  intro φ hk Ω _ P _ X hX E' hE' θ hθΘ hθ Ξ hΞm hΞ I
  have hs0 : 0 < s := one_pos.trans hs1
  have hcube {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hΞm : Measurable Ξ)
      (hΞ : ∀ x, Ξ x ∈ orthogonalGroup (Fin d) ℝ) {σ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
      (hσ : IsTiltLimit hX β hd hv0 θ Ξ σ) (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r)
      (hr1 : r ≤ 1) := (((h φ hk P X hX θ hθΘ Ξ hΞm hΞ).2.2 σ hσ).2.2.2.2.2.2.1 a r hr hr1).2
  obtain ⟨-, hex, h⟩ := h φ hk P X hX θ hθΘ Ξ hΞm hΞ
  refine ⟨hex, fun σ hσ => ?_⟩
  obtain ⟨-, -, hmean, -, hrestart, -, hmom, -⟩ := h σ hσ
  refine ⟨hmean, fun a r hr hr1 => (hmom a r hr hr1).2, fun n => ?_⟩
  obtain ⟨σn, ρ, hσn, -, hρ, hae, hlaw, hrect⟩ := hrestart E' hE' n
  refine ⟨σn, hσn, hae.mono fun ω hω => hω.1, hrect, hae.mono fun ω hω => hω.2.1, ?_⟩
  intro a r hr hr1 A hA
  have hr' : 0 < Real.exp n * r := mul_pos (Real.exp_pos _) hr
  constructor
  · refine setLIntegral_restart_cube_le (G := fun x => x ^ s) (measurable_id.pow_const s) n a hr
      (fun Ξ' hm' ho' τ hτ => ?_) hρ hlaw hA
    refine lintegral_normalized_rpow_le hs0 hC (hcube hm' ho' hτ _ _ hr' hr1) |>.trans_eq ?_
    rw [neg_mul]
  · refine setLIntegral_restart_cube_le (G := fun x => x⁻¹) measurable_inv n a hr
      (fun Ξ' hm' ho' τ hτ => ?_) hρ hlaw hA
    have hb := (hinv φ hk P X hX θ hθΘ Ξ' hm' ho' τ hτ (Real.exp n • a) _ hr'
      (hr1.trans (by norm_num))).2
    simpa only [ENNReal.rpow_neg_one] using hb

end MatrixChaos.Spectra
