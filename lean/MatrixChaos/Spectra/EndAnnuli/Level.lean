module

public import MatrixChaos.Spectra.EndAnnuli.LocalDim
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.energyDir
public import MatrixChaos.Frozen.Defs.upperLocalDim
import MatrixChaos.Common.Direction.EnergyDir
import MatrixChaos.Spectra.EndAnnuli.Direction
import MatrixChaos.Spectra.EndAnnuli.Pathwise
import MatrixChaos.Spectra.ExactDimension.Interpolation
import MatrixChaos.Spectra.Moments.Density
import MatrixChaos.Spectra.Moments.Limit
import MatrixChaos.Spectra.QR.Algebra

/-! # The local dimensions of the energy near almost every root (`12-spectra.tex:177-179`)

For tilts `θ_i → θ_*` with bounded costs, almost every root of the measure of the varying tilt has
the local dimension `A(z_*)` for the energy in the direction of the first column of the frame, if no
coordinate of `z_* = z_{θ_*}` exceeds the first by more than `1`, and for the trace of the energy, if
the first coordinate is the largest. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology Set
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {R : Matrix (Fin d) (Fin d) ℝ}

variable [NeZero d] (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
  {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
  (hv : energyExponent d σS2 β < 2 * d) (hE' : IsSmoothContVersion hX β E')
  (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
  {θ : ℕ → Fin d → ℝ} (hθ : ∀ i, θ i ∈ sumZero d) {M : ℝ} (hθM : ∀ i, θ i ⬝ᵥ θ i ≤ M)
  {θs : Fin d → ℝ} (hlim : Tendsto θ atTop (𝓝 θs)) (hθs : θs ∈ sumZero d)
  {σ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {σn : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d))}
  (hσn : ∀ n, AEMeasurable (σn n) P) (hfin : ∀ n, ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (σn n ω))
  (hrect : ∀ n, ∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q → ∀ A : Set Ω,
    MeasurableSet[bandPast hX n] A → ∫⁻ ω in A, σn n ω Q ∂P = P A * volume Q)
  (hσ : ∀ n, ∀ᵐ ω ∂P, σ ω = (σn n ω).withDensity fun x =>
    ENNReal.ofReal (rootWeight hd hE' (fun _ => hR) θ n ω x))
  {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
  {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hν : IsEnergyLimit hX β ν dens)
  (hpos : 0 < qrLevel d (energyExponent d σS2 β) (tiltPoint d hd (energyExponent d σS2 β) θs hθs))

omit [NeZero d] in
private theorem localDims_of_balls (hd : 2 ≤ d) {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} {s : ℝ} (hs : 0 < s)
    (hu : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
      μ (Metric.ball x (1 / 3 ^ N)) ≤ ENNReal.ofReal ((1 / 3 ^ N : ℝ) ^ (s - δ)))
    (hl : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ENNReal.ofReal ((1 / 3 ^ N : ℝ) ^ (s + δ)) ≤
      μ (Metric.ball x (2 * Real.sqrt d / 3 ^ N))) :
    lowerLocalDim μ x = s ∧ upperLocalDim μ x = s := by
  have hB : 0 < 2 * Real.sqrt d :=
    mul_pos two_pos (Real.sqrt_pos.2 (by exact_mod_cast (show 0 < d by omega)))
  refine localDims_eq_of_triadic_ball_bounds μ x (Real.toNNReal_pos.2 hB) hs fun δ hδ => ?_
  rw [Real.coe_toNNReal _ hB.le]
  exact (hl δ hδ).and (hu δ hδ)

include hS hΩ hk₀ hβ hv hθ hθM hσn hfin hrect hσ hlim hν hpos in
/-- **The local dimension of a directional energy near almost every root**
(`12-spectra.tex:177-179`). -/
theorem ae_rooted_localDims_energyDir (hξ : (fun i => R i 0) ⬝ᵥ (fun i => R i 0) = 1)
    (hgap : topSum 1 (by omega) (tiltPoint d hd (energyExponent d σS2 β) θs hθs) -
      tiltPoint d hd (energyExponent d σS2 β) θs hθs 0 ≤ 1) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω,
      lowerLocalDim (energyDir (ν ω) (dens ω) (hν.1 ω) (fun i => R i 0) hξ) x =
          qrLevel d (energyExponent d σS2 β) (tiltPoint d hd (energyExponent d σS2 β) θs hθs) ∧
        upperLocalDim (energyDir (ν ω) (dens ω) (hν.1 ω) (fun i => R i 0) hξ) x =
          qrLevel d (energyExponent d σS2 β) (tiltPoint d hd (energyExponent d σS2 β) θs hθs) := by
  have hlen (η ρ : ℝ) (hη : 0 < η) (hη2 : η < 1 / 2) (hρ : 0 < ρ) := ae_rooted_eventually_lengths hd
    hS hΩ hβ hk₀ hv hE' hR hθ hθM hlim hθs hσn hfin hrect hσ hη hη2 hρ
  have hu := ae_rooted_energyDir_ball_le hd hS hΩ hk₀ hβ hv hE' hR hR hθ hθM hσn hfin hrect hσ hν hξ
    hpos fun η ρ hη hη2 hρ => (hlen η ρ hη hη2 hρ).mono fun ω h => h.mono fun x h => h.mono
      fun N h y hy => by linarith [(abs_le.1 ((h y hy).2 hgap)).2]
  have hl := ae_rooted_le_energyDir_ball hd hS hΩ hk₀ hβ hv hE' hR hR hθ hθM hσn hfin hrect hσ hν hξ
    (z := tiltPoint d hd (energyExponent d σS2 β) θs hθs 0)
    fun η ρ hη hη2 hρ => (hlen η ρ hη hη2 hρ).mono fun ω h => h.mono fun x h => h.mono
      fun N h y hy => by linarith [(abs_le.1 ((h y hy).2 hgap)).1]
  filter_upwards [hu, hl] with ω hu hl
  filter_upwards [hu, hl] with x hu hl
  exact localDims_of_balls hd hpos hu hl

private theorem trace_ball_le {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {dens : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (h : IsSymPosRadon ν dens)
    {F : Fin d → Matrix (Fin d) (Fin d) ℝ} (hF : ∀ m, (fun i => F m i 0) = Pi.single m 1)
    (hξ : ∀ m, (fun i => F m i 0) ⬝ᵥ (fun i => F m i 0) = 1)
    {x : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hb : ∀ m, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
      energyDir ν dens h (fun i => F m i 0) (hξ m) (Metric.ball x (1 / 3 ^ N)) ≤
        ENNReal.ofReal ((1 / 3 ^ N : ℝ) ^ (s - δ))) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ν (Metric.ball x (1 / 3 ^ N)) ≤
      ENNReal.ofReal ((1 / 3 ^ N : ℝ) ^ (s - δ)) := by
  have hsum := Direction.trace_eq_sum_energyDir h (fun m i => F m i 0) fun i j => by
    rw [hF, hF, single_dotProduct, one_mul, Pi.single_apply]
  filter_upwards [eventually_all.2 fun m => hb m (δ / 2) (half_pos hδ),
    eventually_const_mul_rpow_le (K := d) (show s - δ < s - δ / 2 by linarith)] with N h₁ h₂
  rw [hsum, Measure.sum_apply _ Metric.isOpen_ball.measurableSet, tsum_fintype]
  refine (Finset.sum_le_card_nsmul _ _ _ fun m _ => h₁ m).trans (le_trans (le_of_eq ?_) h₂)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_natCast]

include hS hΩ hk₀ hβ hv hθ hθM hσn hfin hrect hσ hlim hν hpos in
/-- **The local dimension of the trace of the energy near almost every root**
(`12-spectra.tex:177-179`). -/
theorem ae_rooted_localDims_trace
    (htop : topSum 1 (by omega) (tiltPoint d hd (energyExponent d σS2 β) θs hθs) ≤
      tiltPoint d hd (energyExponent d σS2 β) θs hθs 0) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω,
      lowerLocalDim (ν ω) x =
          qrLevel d (energyExponent d σS2 β) (tiltPoint d hd (energyExponent d σS2 β) θs hθs) ∧
        upperLocalDim (ν ω) x =
          qrLevel d (energyExponent d σS2 β) (tiltPoint d hd (energyExponent d σS2 β) θs hθs) := by
  have hlen (η ρ : ℝ) (hη : 0 < η) (hη2 : η < 1 / 2) (hρ : 0 < ρ) := ae_rooted_eventually_lengths hd
    hS hΩ hβ hk₀ hv hE' hR hθ hθM hlim hθs hσn hfin hrect hσ hη hη2 hρ
  have hcol {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
      (fun i => Q i 0) ⬝ᵥ (fun i => Q i 0) = 1 := by
    have h := congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A 0 0)
      ((Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ)
    simpa [Matrix.mul_apply, dotProduct] using h
  have hl := ae_rooted_le_energyDir_ball hd hS hΩ hk₀ hβ hv hE' hR hR hθ hθM hσn hfin hrect hσ hν
    (hcol hR) (z := tiltPoint d hd (energyExponent d σS2 β) θs hθs 0)
    fun η ρ hη hη2 hρ => (hlen η ρ hη hη2 hρ).mono fun ω h => h.mono fun x h => h.mono
      fun N h y hy => by linarith [(abs_le.1 ((h y hy).2 (by linarith))).1]
  choose F hF hF1 using fun m : Fin d => exists_orthogonal_first_column (d := d)
    (ξ := Pi.single m 1) (by rw [single_dotProduct, one_mul, Pi.single_eq_same])
  have hu (m : Fin d) := ae_rooted_energyDir_ball_le hd hS hΩ hk₀ hβ hv hE' hR (hF m) hθ hθM hσn
    hfin hrect hσ hν (hcol (hF m)) hpos fun η ρ hη hη2 hρ =>
      (hlen η ρ hη hη2 hρ).mono fun ω h => h.mono fun x h => h.mono fun N h y hy => by
        have h₁ := (qrLog_exp_bounds (detOneFlow σS2 σΩ2 β E' (innerDepth η N) ω y) (F m) (hF m)
          (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hF m) (innerDepth η N) ω y) 0).2
        exact (Real.exp_le_exp.1 (h₁.trans (h y hy).1)).trans
          (add_le_add (mul_le_mul_of_nonneg_left htop (Nat.cast_nonneg _)) le_rfl)
  filter_upwards [ae_all_iff.2 hu, hl] with ω hu hl
  filter_upwards [ae_all_iff.2 hu, hl] with x hu hl
  exact localDims_of_balls hd hpos (fun δ hδ => trace_ball_le (hν.1 ω) hF1 _ hu hδ)
    fun δ hδ => (hl δ hδ).mono fun N h => h.trans (energyDir_le_trace (hν.1 ω) (hcol hR) _)

end MatrixChaos.Spectra
