module

public import MatrixChaos.Spectra.TiltAssembly.UniformMass
import MatrixChaos.Spectra.TiltUniform.Nearby
import MatrixChaos.Spectra.Variational.Geometry

/-! The finite-depth masses at real tilts, and their comparison at nearby tilts
(`12-spectra.tex:161`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Ξ₀ : Matrix (Fin d) (Fin d) ℝ}

/-- At a real tilt the complex mass is the integral of the real weight. -/
theorem complexTiltMass_ofReal (hd : 2 ≤ d) (hv0 : 0 < energyExponent d σS2 β)
    (hE' : IsSmoothContVersion hX β E') (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (Q : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) (ω : Ω) {θ : Fin d → ℝ} (hθ : θ ∈ sumZero d) :
    let v := energyExponent d σS2 β
    complexTiltMass hd hE' hΞ₀ Q n ω (fun i => (θ i : ℂ)) =
      ((∫ x in Q, Real.exp (θ ⬝ᵥ (frameLog hE' hΞ₀ n ω x - (n : ℝ) • qrDrift d hd v) -
        qrRate d hd v hv0 (tiltPoint d hd v θ hθ) * n) : ℝ) : ℂ) := by
  intro v
  simp only [complexTiltMass, complexTiltParameter_ofReal hθ]
  rw [← integral_complex_ofReal]
  exact integral_congr_ae (.of_forall fun x => complexTiltWeight_ofReal hd hv0 hθ _ _)

private theorem integrableOn_realWeight (hd : 2 ≤ d) (hv0 : 0 < energyExponent d σS2 β)
    (hE' : IsSmoothContVersion hX β E') (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : MeasurableSet Q) (hQb : Bornology.IsBounded Q)
    (n : ℕ) (ω : Ω) {θ : Fin d → ℝ} (hθ : θ ∈ sumZero d) :
    let v := energyExponent d σS2 β
    IntegrableOn (fun x => Real.exp (θ ⬝ᵥ (frameLog hE' hΞ₀ n ω x - (n : ℝ) • qrDrift d hd v) -
        qrRate d hd v hv0 (tiltPoint d hd v θ hθ) * n)) Q := by
  intro v
  have h := (differentiable_complexTiltMass hd hE' hΞ₀ hQ hQb n ω).1 (fun i => (θ i : ℂ))
  rw [complexTiltParameter_ofReal hθ] at h
  refine (Complex.reCLM.integrable_comp h).congr (.of_forall fun x => ?_)
  change (complexTiltWeight _ _ _ _).re = _
  rw [complexTiltWeight_ofReal hd hv0 hθ, Complex.ofReal_re]

/-- The finite-depth masses of nearby tilts are comparable where the lengths grow linearly. -/
theorem complexTiltMass_re_le (hd : 2 ≤ d) (hv0 : 0 < energyExponent d σS2 β)
    (hE' : IsSmoothContVersion hX β E') (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : MeasurableSet Q) (hQb : Bornology.IsBounded Q)
    {n : ℕ} {ω : Ω} {C₁ R : ℝ} (hC₁ : ∀ x ∈ Q, ‖frameLog hE' hΞ₀ n ω x‖ ≤ C₁ * n)
    {θ θ' : Fin d → ℝ} (hθ : θ ∈ sumZero d) (hθ' : θ' ∈ sumZero d) (hR : ‖θ‖ ≤ R) (hR' : ‖θ'‖ ≤ R) :
    let v := energyExponent d σS2 β
    (complexTiltMass hd hE' hΞ₀ Q n ω (fun i => (θ i : ℂ))).re ≤
      Real.exp ((d * (C₁ + ‖qrDrift d hd v‖) + spectraK d hd v * d * R) * n * ‖θ - θ'‖) *
        (complexTiltMass hd hE' hΞ₀ Q n ω (fun i => (θ' i : ℂ))).re := by
  intro v
  let ℓ := qrDrift d hd v
  rw [complexTiltMass_ofReal hd hv0 hE' hΞ₀ Q n ω hθ,
    complexTiltMass_ofReal hd hv0 hE' hΞ₀ Q n ω hθ',
    Complex.ofReal_re, Complex.ofReal_re]
  refine integral_tiltExp_le_of_log_comparison
    (integrableOn_realWeight hd hv0 hE' hΞ₀ hQ hQb n ω hθ)
    (integrableOn_realWeight hd hv0 hE' hΞ₀ hQ hQb n ω hθ') ?_
  filter_upwards [ae_restrict_mem hQ] with x hx
  let Z := frameLog hE' hΞ₀ n ω x - (n : ℝ) • ℓ
  have hZ : ‖Z‖ ≤ (C₁ + ‖ℓ‖) * n := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n), add_mul, mul_comm (‖ℓ‖)]
    exact add_le_add (hC₁ x hx) le_rfl
  have hdot : (θ - θ') ⬝ᵥ Z ≤ d * (‖θ - θ'‖ * ‖Z‖) := by
    calc
      _ ≤ ∑ _i : Fin d, ‖θ - θ'‖ * ‖Z‖ := by
        refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm (θ - θ') i) (norm_le_pi_norm Z i) (abs_nonneg _)
          (norm_nonneg _)
      _ = _ := by simp
  have hrate := (abs_le.1 (abs_tiltRate_sub_le hd hv0 hθ hθ' hR hR')).1
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ (norm_nonneg (θ - θ')))
    (Nat.cast_nonneg (α := ℝ) d)
  have h₂ := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg (α := ℝ) n)
  rw [sub_dotProduct] at hdot
  change θ ⬝ᵥ Z - _ * (n : ℝ) - (θ' ⬝ᵥ Z - _ * (n : ℝ)) ≤ _
  linear_combination hdot + h₁ + h₂

end MatrixChaos.Spectra
