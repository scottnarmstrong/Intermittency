module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.SatisfiesK1
import MatrixChaos.Spectra.Brownian.Pathwise
import MatrixChaos.Spectra.Tilt.BandField
import MatrixChaos.Spectra.Tilt.Restart
import MatrixChaos.Spectra.Tilt.ScaleMeasure
import Mathlib.Topology.Instances.Matrix

/-! The mass of a set after a restart (`12-spectra.tex:90`): a lower bound by the norm of the flow
at the restart time and the mass of the restarted measure, whose law is that of a tilt measure. -/

public section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hd : 2 ≤ d} {hv0 : 0 < energyExponent d σS2 β}
  {θ : Fin d → ℝ} {hθ : θ ∈ sumZero d}
  {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- Powers of nonpositive order reverse inequalities in `ℝ≥0∞`. -/
theorem ennreal_rpow_le_rpow_of_nonpos {x y : ℝ≥0∞} (h : x ≤ y) {z : ℝ} (hz : z ≤ 0) :
    y ^ z ≤ x ^ z := by
  have h' := ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h (neg_nonneg.2 hz))
  rwa [← ENNReal.rpow_neg, ← ENNReal.rpow_neg, neg_neg] at h'

/-- The supremum of `|Γ_t|^p` over a ball. -/
@[expose] noncomputable def flowBallSup (σS2 σΩ2 β : ℝ)
    (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (t : ℝ≥0) (p : ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (R : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ y ∈ Metric.ball c R, ENNReal.ofReal (matrixOpNorm (detOneFlow σS2 σΩ2 β E' t ω y) ^ p)

/-- After a restart the mass of a set in a ball is at least a negative power of the norm of the
flow on the ball times a restarted mass, whose law is that of tilt measures with random frames. -/
theorem exists_restart_mass (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hk₀ : SatisfiesK1 k₀)
    (hk₀1 : k₀ 0 = 1)
    (hE' : IsSmoothContVersion hX β E') (hv : energyExponent d σS2 β < 2 * d)
    (hI : qrRate d hd (energyExponent d σS2 β) hv0
      (tiltPoint d hd (energyExponent d σS2 β) θ hθ) < d)
    (H : ∀ (Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (hΞm : Measurable Ξ)
      (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ),
      ∃ τ : Ω → Measure (EuclideanSpace ℝ (Fin d)), IsTiltLimit hX β hd hv0 θ Ξ τ ∧
        (∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Measurable f → (∃ c, ∀ x, |f x| ≤ c) →
          Bornology.IsBounded (Function.support f) →
          ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => ∫ x, f x * tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ
            j ω x (detOneFlow_mul_frame_det_ne_zero hE' hΞ j ω x)) atTop (𝓝 (∫ x, f x ∂τ ω))) ∧
        ∀ A, MeasurableSet A → ∫⁻ ω, τ ω A ∂P = volume A)
    {B : ℝ} (hB : 0 < B)
    (hBw : ∀ (Γ O : Matrix (Fin d) (Fin d) ℝ), O ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ hG : (Γ * O).det ≠ 0, Γ.det = 1 → ∀ t : ℝ, 0 ≤ t →
        1 ≤ matrixOpNorm Γ ∧ Real.exp (-(B * t)) * matrixOpNorm Γ ^ (-B) ≤
          Real.exp (θ ⬝ᵥ (qrLog (Γ * O) hG - t • qrDrift d hd (energyExponent d σS2 β)) -
            qrRate d hd (energyExponent d σS2 β) hv0
              (tiltPoint d hd (energyExponent d σS2 β) θ hθ) * t))
    {σ : Ω → Measure (EuclideanSpace ℝ (Fin d))} (hσ : IsTiltLimit hX β hd hv0 θ Ξ σ) (n : ℕ)
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : MeasurableSet Q) {c : EuclideanSpace ℝ (Fin d)}
    {R : ℝ} (hR : 0 < R) (hQR : Q ⊆ Metric.ball c R) {p : ℝ} (hp : 0 < p) :
    ∃ (Y : Ω → ℝ≥0∞) (Ξ' : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
      (ρ : Ω × Ω → Measure (EuclideanSpace ℝ (Fin d))), AEMeasurable Y P ∧
      (∀ᵐ ω ∂P, IsTiltLimit hX β hd hv0 θ (Ξ' ω) (fun u => ρ (ω, u))) ∧
      (∀ᵐ ω ∂P, 1 ≤ flowBallSup σS2 σΩ2 β E' n p c R ω ∧ ENNReal.ofReal (Real.exp (-(B * n))) *
        flowBallSup σS2 σΩ2 β E' n p c R ω ^ (-(B / p)) * Y ω ≤ σ ω Q) ∧
      ∀ F : ℝ≥0∞ → ℝ≥0∞, Measurable F → ∫⁻ ω, F (Y ω) ∂P =
        ∫⁻ ω, (∫⁻ u, F (ENNReal.ofReal (Real.exp (-(d * (n : ℝ)))) *
          ρ (ω, u) ((fun y => Real.exp (-(n : ℝ)) • y) ⁻¹' Q)) ∂P) ∂P := by
  obtain ⟨_, hΞm, hΞ, _⟩ := id hσ
  obtain ⟨σn, ρ, hσn, _, hρ, hdens, hlaw, _⟩ :=
    tilt_restart_of_tests (hθ := hθ) hk₀ hk₀1 hE' hv hI H hΞm hΞ hσ n
  refine ⟨fun ω => σn ω Q, _, ρ, (Measure.measurable_coe hQ).comp_aemeasurable hσn, hρ, ?_,
    fun F hF => ?_⟩
  · filter_upwards [hdens, ae_forall_det_detOneFlow hd hS hΩ hk₀ hk₀1 hE'] with ω hω hdet
    have hle (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ Metric.ball c R) :
        ENNReal.ofReal (matrixOpNorm (detOneFlow σS2 σΩ2 β E' n ω x) ^ p) ≤
          flowBallSup σS2 σΩ2 β E' n p c R ω :=
      le_iSup₂ (f := fun y (_ : y ∈ Metric.ball c R) =>
        ENNReal.ofReal (matrixOpNorm (detOneFlow σS2 σΩ2 β E' n ω y) ^ p)) x hx
    refine ⟨?_, ?_⟩
    · have h1 := (hBw (detOneFlow σS2 σΩ2 β E' n ω c) (Ξ c) (hΞ c)
        (detOneFlow_mul_frame_det_ne_zero hE' hΞ n ω c) (hdet n c) 0 le_rfl).1
      exact (ENNReal.one_le_ofReal.2 (Real.one_le_rpow h1 hp.le)).trans
        (hle c (Metric.mem_ball_self hR))
    rw [hω.2.1, withDensity_apply _ hQ, ← setLIntegral_const]
    refine setLIntegral_mono_ae' hQ (.of_forall fun x hx => ?_)
    obtain ⟨h1, hw⟩ := hBw (detOneFlow σS2 σΩ2 β E' n ω x) (Ξ x) (hΞ x)
      (detOneFlow_mul_frame_det_ne_zero hE' hΞ n ω x) (hdet n x) (n : ℝ≥0) (NNReal.coe_nonneg _)
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hw)
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _), NNReal.coe_natCast]
    refine mul_le_mul_right ?_ _
    have h0 : 0 < matrixOpNorm (detOneFlow σS2 σΩ2 β E' n ω x) := one_pos.trans_le h1
    refine (ennreal_rpow_le_rpow_of_nonpos (hle x (hQR hx)) (neg_nonpos.2 (by positivity))).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos h0 _), ← Real.rpow_mul h0.le]
    congr 2
    field_simp
  · obtain ⟨g, _, hg, hgA⟩ := hlaw (fun μ => F (μ Q)) (hF.comp (Measure.measurable_coe hQ))
    have h := hgA univ MeasurableSet.univ
    rw [Measure.restrict_univ] at h
    refine h.trans ((lintegral_congr_ae hg).trans (lintegral_congr fun ω => lintegral_congr
      fun u => ?_))
    exact congrArg F (scaleMeasure_apply n (ρ (ω, u)) hQ)

end MatrixChaos.Spectra
