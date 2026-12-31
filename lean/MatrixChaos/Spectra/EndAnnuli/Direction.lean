module

public import MatrixChaos.Spectra.EndAnnuli.LocalDim
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.energyDir
import MatrixChaos.Spectra.EndAnnuli.Cube
import MatrixChaos.Spectra.EndTilt.Subcritical
import MatrixChaos.Spectra.Moments.Density
import MatrixChaos.Spectra.Variational.Geometry

/-! # Balls of the directional energies near almost every root (`12-spectra.tex:179`)

Bounds for the lengths of the flow in a constant frame around almost every root of a varying tilt
give the masses of the balls for the energy in the direction of the first column. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology Set
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {R F : Matrix (Fin d) (Fin d) ℝ}

variable [NeZero d] (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
  {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
  (hv : energyExponent d σS2 β < 2 * d) (hE' : IsSmoothContVersion hX β E')
  (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hF : F ∈ Matrix.orthogonalGroup (Fin d) ℝ)
  {θ : ℕ → Fin d → ℝ} (hθ : ∀ i, θ i ∈ sumZero d) {M : ℝ} (hθM : ∀ i, θ i ⬝ᵥ θ i ≤ M)
  {σ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {σn : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d))}
  (hσn : ∀ n, AEMeasurable (σn n) P) (hfin : ∀ n, ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (σn n ω))
  (hrect : ∀ n, ∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q → ∀ A : Set Ω,
    MeasurableSet[bandPast hX n] A → ∫⁻ ω in A, σn n ω Q ∂P = P A * volume Q)
  (hσ : ∀ n, ∀ᵐ ω ∂P, σ ω = (σn n ω).withDensity fun x =>
    ENNReal.ofReal (rootWeight hd hE' (fun _ => hR) θ n ω x))
  {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
  {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hν : IsEnergyLimit hX β ν dens)
  (hξ : (fun i => F i 0) ⬝ᵥ (fun i => F i 0) = 1) {z : ℝ}

include hS hΩ hk₀ hβ hv hF hθ hθM hσn hfin hrect hσ in
/-- The energy in the direction of the first column of `F` has no atoms, and bounds for the lengths
give the masses of the annuli and of the cubes. -/
private theorem ae_rooted_energyDir_annulus_cube :
    ∃ μ : Ω → Measure (EuclideanSpace ℝ (Fin d)),
      (∀ᵐ ω ∂P, μ ω = energyDir (ν ω) (dens ω) (hν.1 ω) (fun i => F i 0) hξ) ∧
      (∀ᵐ ω ∂P, ∀ x, μ ω {x} = 0) ∧
      ((∀ η ρ : ℝ, 0 < η → η < 1 / 2 → 0 < ρ → ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω, ∀ᶠ N : ℕ in atTop,
      ∀ y ∈ Metric.ball x (2 * Real.sqrt d * (1 / 3 ^ N)),
        bandLengths hE' (fun _ => hF) (innerDepth η N) ω y 0 ≤
          innerDepth η N * z + ρ * (N * Real.log 3)) →
        ∀ δ : ℝ, 0 < δ → ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω, ∀ᶠ N : ℕ in atTop,
          μ ω {y | y - x ∈ rootAnnulus d N} ≤ ENNReal.ofReal ((1 / 3 ^ N : ℝ) ^
            (d + spectraB d (energyExponent d σS2 β) - 2 * z - δ))) ∧
      ((∀ η ρ : ℝ, 0 < η → η < 1 / 2 → 0 < ρ → ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω, ∀ᶠ N : ℕ in atTop,
      ∀ y ∈ Metric.ball x (2 * Real.sqrt d * (1 / 3 ^ N)),
        innerDepth η N * z - ρ * (N * Real.log 3) ≤
          bandLengths hE' (fun _ => hF) (innerDepth η N) ω y 0) →
        ∀ δ : ℝ, 0 < δ → ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω, ∀ᶠ N : ℕ in atTop,
          ENNReal.ofReal ((1 / 3 ^ N : ℝ) ^
            (d + spectraB d (energyExponent d σS2 β) - 2 * z + δ)) ≤
              μ ω {y | y - x ∈ rootCube d N}) := by
  have hv0 : 0 < energyExponent d σS2 β := by unfold energyExponent tensorB; positivity
  have hk := spectraK_pos hd hv0
  obtain ⟨μ, μn, C, hμf, hvague, hμn, hμfin, hμrect, hμ, hC, hinv, -, hdim, hdir⟩ :=
    exists_subcritical_tilt hd hS hΩ hk₀ hβ hv hv0 hE' hF thetaE_mem_sumZero
      (by rw [qrRate_thetaE hd hv0]; linarith)
  rw [qrRate_thetaE hd hv0] at hdim
  have hM (i : ℕ) : spectraK d hd (energyExponent d σS2 β) / 2 * (θ i ⬝ᵥ θ i) ≤
      spectraK d hd (energyExponent d σS2 β) / 2 * M :=
    mul_le_mul_of_nonneg_left (hθM i) (by positivity)
  exact ⟨μ, hdir rfl ν dens hν hξ,
    hdim.mono fun ω h => measure_singleton_eq_zero_of_lowerLocalDim (by linarith) h,
    fun hlen δ hδ => ae_rooted_eventually_annulus_le hd hS hΩ hk₀ hβ hv hE' measurable_const
      (fun _ => hR) hF hθ hM hσn hfin hrect hσ hμf hvague hlen hδ,
    fun hlen δ hδ => ae_rooted_eventually_le_cube hd hS hΩ hk₀ hβ hv hE' measurable_const
      (fun _ => hR) hF hθ hM hσn hfin hrect hσ hμf hvague hμn hμfin hμrect hμ hC hinv hlen hδ⟩

include hS hΩ hk₀ hβ hv hF hθ hθM hσn hfin hrect hσ in
/-- **The masses of balls near almost every root, from above** (`12-spectra.tex:179`). -/
theorem ae_rooted_energyDir_ball_le (hz : 0 < d + spectraB d (energyExponent d σS2 β) - 2 * z)
    (hlen : ∀ η ρ : ℝ, 0 < η → η < 1 / 2 → 0 < ρ → ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω, ∀ᶠ N : ℕ in atTop,
      ∀ y ∈ Metric.ball x (2 * Real.sqrt d * (1 / 3 ^ N)),
        bandLengths hE' (fun _ => hF) (innerDepth η N) ω y 0 ≤
          innerDepth η N * z + ρ * (N * Real.log 3)) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
      energyDir (ν ω) (dens ω) (hν.1 ω) (fun i => F i 0) hξ (Metric.ball x (1 / 3 ^ N)) ≤
        ENNReal.ofReal ((1 / 3 ^ N : ℝ) ^
          (d + spectraB d (energyExponent d σS2 β) - 2 * z - δ)) := by
  obtain ⟨μ, hμ, hatom, hann, -⟩ := ae_rooted_energyDir_annulus_cube hd hS hΩ hk₀ hβ hv hE' hR hF hθ
    hθM hσn hfin hrect hσ hν hξ (z := z)
  filter_upwards [ae_all_iff.2 fun k : ℕ => hann hlen (1 / ((k : ℝ) + 1)) (by positivity), hatom, hμ]
    with ω h₁ h₂ h₃
  filter_upwards [ae_all_iff.2 h₁] with x h₁ δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hδ hz)
  exact h₃ ▸ eventually_ball_le_of_annuli (h₂ x) (by linarith [hk.trans_le (min_le_right _ _)])
    (by linarith [hk.trans_le (min_le_left _ _)]) (h₁ k)

include hS hΩ hk₀ hβ hv hF hθ hθM hσn hfin hrect hσ in
/-- **The masses of balls near almost every root, from below** (`12-spectra.tex:179`). -/
theorem ae_rooted_le_energyDir_ball
    (hlen : ∀ η ρ : ℝ, 0 < η → η < 1 / 2 → 0 < ρ → ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω, ∀ᶠ N : ℕ in atTop,
      ∀ y ∈ Metric.ball x (2 * Real.sqrt d * (1 / 3 ^ N)),
        innerDepth η N * z - ρ * (N * Real.log 3) ≤
          bandLengths hE' (fun _ => hF) (innerDepth η N) ω y 0) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
      ENNReal.ofReal ((1 / 3 ^ N : ℝ) ^
          (d + spectraB d (energyExponent d σS2 β) - 2 * z + δ)) ≤
        energyDir (ν ω) (dens ω) (hν.1 ω) (fun i => F i 0) hξ
          (Metric.ball x (2 * Real.sqrt d / 3 ^ N)) := by
  obtain ⟨μ, hμ, -, -, hcube⟩ := ae_rooted_energyDir_annulus_cube hd hS hΩ hk₀ hβ hv hE' hR hF hθ
    hθM hσn hfin hrect hσ hν hξ (z := z)
  filter_upwards [ae_all_iff.2 fun k : ℕ => hcube hlen (1 / ((k : ℝ) + 1)) (by positivity), hμ]
    with ω h₁ h₃
  filter_upwards [ae_all_iff.2 h₁] with x h₁ δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  filter_upwards [h₁ k] with N hN
  refine h₃ ▸ (one_div_pow_rpow_anti N (by linarith)).trans (hN.trans (measure_mono fun y hy => ?_))
  have h0 : 0 < Real.sqrt d * (1 / 3 ^ N) := by
    have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    positivity
  rw [Metric.mem_ball, dist_eq_norm, div_eq_mul_one_div]
  linarith [norm_le_of_mem_rootCube hy]

end MatrixChaos.Spectra
