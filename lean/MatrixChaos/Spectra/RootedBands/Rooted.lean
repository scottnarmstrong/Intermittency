module

public import MatrixChaos.Spectra.RootedBands.RootTail
import MatrixChaos.Frozen.SatisfiesK2_apply_zero
import MatrixChaos.Spectra.RootedBands.Density
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # The rooted measure of a tilt and its bad event (`12-spectra.tex:137`, `12-spectra.tex:175`)

`σ` is a random measure which restarts at the band `n` from a measure `σn`: `σ = w_n σn`, where
`σn` has conditional mean the Lebesgue measure given the past. The hypotheses are those of the
restart clause of Lemma 12.5(ii); by `tiltWeight_ae_eq_variableTilt` its density at the band `n`
is `variableTilt` for a constant tilt. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

universe uLaw

section Density

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σ σn : Ω → Measure (EuclideanSpace ℝ (Fin d))}

/-- **The finite-horizon rooted density** (`12-spectra.tex:137`, `12-spectra.tex:175`): on `𝓕_n ⊗ 𝓑`
the rooted measure `P(dω) σ ω (dx)` of a varying tilt has the density `w_n` with respect to
`P ⊗ dx`. -/
theorem lintegral_rooted_eq_variableTilt (hk₀1 : k₀ 0 = 1) (hd : 2 ≤ d)
    (hE' : IsSmoothContVersion hX β E') (hΞm : Measurable Ξ)
    (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) (θ : ℕ → Fin d → ℝ) (n : ℕ)
    (hσn : AEMeasurable σn P) (hfin : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (σn ω))
    (hrect : ∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q → ∀ A : Set Ω,
      MeasurableSet[bandPast hX n] A → ∫⁻ ω in A, σn ω Q ∂P = P A * volume Q)
    (hσ : ∀ᵐ ω ∂P, σ ω = (σn ω).withDensity fun x => ENNReal.ofReal
      (variableTilt d hd (energyExponent d σS2 β) θ (fun i => bandLengths hE' hΞ i ω x) n))
    {F : Ω × EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hF : Measurable[(bandPast hX n).prod inferInstance] F) :
    AEMeasurable (fun ω => ∫⁻ x, F (ω, x) ∂σ ω) P ∧
      ∫⁻ ω, ∫⁻ x, F (ω, x) ∂σ ω ∂P = ∫⁻ ω, ∫⁻ x, ENNReal.ofReal
        (variableTilt d hd (energyExponent d σS2 β) θ (fun i => bandLengths hE' hΞ i ω x) n) *
          F (ω, x) ∂volume ∂P :=
  lintegral_rooted_eq ((bandPast hX).le n) hσn hfin hrect
    (measurable_rootDensity hk₀1 hE' hΞm hΞ hd _ θ n) hF hσ

end Density

variable {d : ℕ}

/-- **The rooted mass of the bad event** (`12-spectra.tex:137`): over a Borel set `U`, for fixed and
varying tilts of bounded size and `n ≤ t`, it is at most `C |U| (t + 1) (e^{-c ε² t} + e^{-ε t})`. -/
theorem exists_lintegral_rooted_rootBadSet_le (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ} (hS : 0 < σS2)
    (hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0) (k₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hv : energyExponent d σS2 β < 2 * d) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
      ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hX : IsSepNoise P X σS2 σΩ2 k₀)
        (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hE' : IsSmoothContVersion hX β E')
        (Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (_ : Measurable Ξ)
        (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ)
        (θ : ℕ → Fin d → ℝ), (∀ i, θ i ∈ sumZero d) → (∀ i, θ i ⬝ᵥ θ i ≤ R) →
        ∀ (n : ℕ) (σ σn : Ω → Measure (EuclideanSpace ℝ (Fin d))), AEMeasurable σn P →
          (∀ᵐ ω ∂P, IsLocallyFiniteMeasure (σn ω)) →
          (∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q → ∀ A : Set Ω,
            MeasurableSet[bandPast hX n] A → ∫⁻ ω in A, σn ω Q ∂P = P A * volume Q) →
          (∀ᵐ ω ∂P, σ ω = (σn ω).withDensity fun x => ENNReal.ofReal
            (variableTilt d hd (energyExponent d σS2 β) θ
              (fun i => bandLengths hE' hΞ i ω x) n)) →
          ∀ (U : Set (EuclideanSpace ℝ (Fin d))), MeasurableSet U →
          ∀ (t ε : ℝ), 0 < t → (n : ℝ) ≤ t → 0 ≤ ε →
            AEMeasurable (fun ω =>
              σ ω {x ∈ U | (ω, x) ∈ rootBadSet hd hE' hΞ θ n (ε * t) (ε * t)}) P ∧
            ∫⁻ ω, σ ω {x ∈ U | (ω, x) ∈ rootBadSet hd hE' hΞ θ n (ε * t) (ε * t)} ∂P ≤
              volume U * ENNReal.ofReal (C * (t + 1) *
                (Real.exp (-(c * ε ^ 2 * t)) + Real.exp (-(ε * t)))) := by
  obtain ⟨C, hC, c, hc, h⟩ := exists_lintegral_rootBadSet_le.{uLaw} hd hS hΩ hβ k₀ hv R
  refine ⟨C, hC, c, hc, ?_⟩
  intro φ hk₀ Ω _ P _ X hX E' hE' Ξ hΞm hΞ θ hθ hθR n σ σn hσn hfin hrect hσ U hU t ε ht hnt hε
  have hk₀1 := hk₀.apply_zero hd
  exact lintegral_rooted_set_le ((bandPast hX).le n) hσn hfin hrect
    (measurable_rootDensity hk₀1 hE' hΞm hΞ hd _ θ n) hσ
    (measurableSet_rootBadSet hk₀1 hd hE' hΞm hΞ θ n _ _)
    (fun x => h φ hk₀ P X hX E' hE' Ξ hΞ θ hθ hθR x n t ε ht hnt hε) hU

private theorem summable_tail (C : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Summable fun n : ℕ => C * ((n : ℝ) + 1 + 1) *
      (Real.exp (-(a * ((n : ℝ) + 1))) + Real.exp (-(b * ((n : ℝ) + 1)))) := by
  have h {r : ℝ} (hr : 0 < r) :
      Summable fun n : ℕ => ((n : ℝ) + 1 + 1) * Real.exp (-(r * ((n : ℝ) + 1))) := by
    have h₁ := Real.summable_pow_mul_exp_neg_nat_mul 1 hr
    have h₀ := Real.summable_pow_mul_exp_neg_nat_mul 0 hr
    refine ((h₁.add (h₀.mul_left 2)).mul_right (Real.exp (-r))).congr fun n => ?_
    rw [show -(r * ((n : ℝ) + 1)) = -r * n + -r by ring, Real.exp_add]
    ring
  refine (((h ha).add (h hb)).mul_left C).congr fun n => ?_
  ring

/-- **The almost sure rates at the root** (`12-spectra.tex:175`): for a random measure which
restarts at every band, almost surely, at almost every point, `max_{m ≤ n} |L(m, x) - mean| ≤ ε n`
and `max_{i < n} Υ_i(x) ≤ e^{ε n}` for all large `n`, for every `ε > 0`. -/
theorem ae_rooted_eventually_bands (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ} (hS : 0 < σS2)
    (hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0) {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hv : energyExponent d σS2 β < 2 * d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {hX : IsSepNoise P X σS2 σΩ2 k₀}
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsSmoothContVersion hX β E')
    {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hΞm : Measurable Ξ)
    (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {θ : ℕ → Fin d → ℝ} (hθ : ∀ i, θ i ∈ sumZero d) {R : ℝ} (hθR : ∀ i, θ i ⬝ᵥ θ i ≤ R)
    {σ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {σn : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hσn : ∀ n, AEMeasurable (σn n) P) (hfin : ∀ n, ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (σn n ω))
    (hrect : ∀ n, ∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q → ∀ A : Set Ω,
      MeasurableSet[bandPast hX n] A → ∫⁻ ω in A, σn n ω Q ∂P = P A * volume Q)
    (hσ : ∀ n, ∀ᵐ ω ∂P, σ ω = (σn n ω).withDensity fun x => ENNReal.ofReal
      (variableTilt d hd (energyExponent d σS2 β) θ (fun i => bandLengths hE' hΞ i ω x) n)) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (∀ m ≤ n, euclidNorm (bandLengths hE' hΞ m ω x -
        variableTiltMean d hd (energyExponent d σS2 β) θ m) ≤ ε * n) ∧
      ∀ i < n, bandModulus hE' i ω x ≤ ENNReal.ofReal (Real.exp (ε * n)) := by
  obtain ⟨C, hC, c, hc, h⟩ := exists_lintegral_rootBadSet_le hd hS hΩ hβ k₀ hv R
  have hk₀1 := hk₀.apply_zero hd
  have key (q : ℕ) : ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω, ∀ᶠ n : ℕ in atTop, (ω, x) ∉
      rootBadSet hd hE' hΞ θ (n + 1) (1 / ((q : ℝ) + 1) * ((n : ℝ) + 1))
        (1 / ((q : ℝ) + 1) * ((n : ℝ) + 1)) := by
    have hε : 0 < 1 / ((q : ℝ) + 1) := by positivity
    refine ae_rooted_eventually_notMem (ℱ := fun n => bandPast hX (n + 1))
      (fun n => (bandPast hX).le _) (fun n => hσn (n + 1)) (fun n => hfin (n + 1))
      (fun n => hrect (n + 1))
      (fun n => measurable_rootDensity hk₀1 hE' hΞm hΞ hd _ θ (n + 1)) (fun n => hσ (n + 1))
      (fun n => measurableSet_rootBadSet hk₀1 hd hE' hΞm hΞ θ (n + 1) _ _)
      (fun n x => h φ hk₀ P X hX E' hE' Ξ hΞ θ hθ hθR x (n + 1) ((n : ℝ) + 1) _ (by positivity)
        (by push_cast; exact le_rfl) hε.le) ?_
    have hs := summable_tail C (mul_pos hc (pow_pos hε 2)) hε
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_all_iff.2 key] with ω hω
  filter_upwards [ae_all_iff.2 hω] with x hx ε hε
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  filter_upwards [hx q] with n hn
  have hle : 1 / ((q : ℝ) + 1) * ((n : ℝ) + 1) ≤ ε * (n + 1 : ℕ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right hq.le (by positivity)
  rw [rootBadSet, Set.mem_ofPred_eq, not_or] at hn
  obtain ⟨h₁, h₂⟩ := hn
  push Not at h₁ h₂
  exact ⟨fun m hm => (h₁ m hm).trans hle, fun i hi => (h₂ i hi).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hle))⟩

end MatrixChaos.Spectra
