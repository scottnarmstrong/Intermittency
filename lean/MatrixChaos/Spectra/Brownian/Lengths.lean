module

public import MatrixChaos.Spectra.Brownian.Conditional
import MatrixChaos.Spectra.Brownian.JointLaw
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1

/-! # Lemma 12.4: lengths in a frame

Source: *Matrix multiplicative chaos*, `sections/12-spectra.tex:53-68`. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Lemma 12.4 (`12-spectra.tex:53-60`), for `x ∈ ℝ^d`, a deterministic frame `Ξ = Ξ(x)` and
`L(t) = L(t, x) = qrLog (Γ_t(x) Ξ)`:
(i) `L` is a Brownian motion on `𝔞` with drift `ℓ` and covariance `k P_𝔞`;
(ii) for an integer `n ≥ 0`, `L(n + ·) - L(n)` is the process `L` of `Γ_{n,n+·}` with the frame
`O_n(x)`, independent of `𝓕_n`, with the law in (i);
(iii) `|Γ_t(x)⁻¹|⁻¹ ≤ e^{L_i(t)} ≤ |Γ_t(x)|` for every `i`, hence
`|L_i(t)| ≤ (d - 1) log |Γ_t(x)|`. -/
theorem qrLog_brownian (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (hv : energyExponent d σS2 β < 2 * d)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsSmoothContVersion hX β E') (x : EuclideanSpace ℝ (Fin d))
    {Ξ : Matrix (Fin d) (Fin d) ℝ} (hΞ : Ξ ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    let v := energyExponent d σS2 β
    let S : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of fun i j => spectraK d hd v * (projSumZero d (Pi.single j 1)) i
    let G := fun t ω => detOneFlow σS2 σΩ2 β E' t ω x * Ξ
    have hG : ∀ t ω, (G t ω).det ≠ 0 := fun t ω =>
      detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ) t ω x
    let L : ℝ≥0 → Ω → Fin d → ℝ := fun t ω => qrLog (G t ω) (hG t ω)
    IsDriftedBrownian L (qrDrift d hd v) S P ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, L t ω ∈ sumZero d) ∧
    (∀ n : ℕ,
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        let B := bandFlow σS2 σΩ2 β E' n (n + t) ω x (le_add_of_nonneg_right t.2)
          (detOneFlow_det_ne_zero hE' n ω x)
        let O := qrFrame (G n ω) (hG n ω)
        have hBO : (B * O).det ≠ 0 := by
          have hB : B.det ≠ 0 := by
            dsimp [B, bandFlow]
            rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
            exact mul_ne_zero (detOneFlow_det_ne_zero hE' _ ω x)
              (inv_ne_zero (detOneFlow_det_ne_zero hE' n ω x))
          rw [Matrix.det_mul]
          exact mul_ne_zero hB ((Matrix.UnitaryGroup.det_isUnit
            ⟨O, qrFrame_mem_orthogonalGroup (G n ω) (hG n ω)⟩).ne_zero)
        L (n + t) ω - L n ω = qrLog (B * O) hBO) ∧
      Indep (MeasurableSpace.comap (fun ω (t : ℝ≥0) => L (n + t) ω - L n ω) inferInstance)
        (augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t)) n) P ∧
      IsDriftedBrownian (fun t ω => L (n + t) ω - L n ω) (qrDrift d hd v) S P) ∧
    ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : Fin d),
      (matrixOpNorm (detOneFlow σS2 σΩ2 β E' t ω x)⁻¹)⁻¹ ≤ Real.exp (L t ω i) ∧
      Real.exp (L t ω i) ≤ matrixOpNorm (detOneFlow σS2 σΩ2 β E' t ω x) ∧
      |L t ω i| ≤ ((d : ℝ) - 1) * Real.log (matrixOpNorm (detOneFlow σS2 σΩ2 β E' t ω x)) := by
  have hk₀1 : k₀ 0 = 1 := by
    rw [hk₀.2.2.2.2.2.2 0]
    simpa only [sub_zero, one_mul, pow_two] using hk₀.2.2.2.2.2.1
  exact qrLog_brownian_of_gaussianMarginals hd hS hΩ hk₀ hX hβ hv hE' x hΞ fun t =>
    hasGaussianLaw_qrLog_detOneFlow hd hS hΩ (SatisfiesK2.satisfiesK1 hd hk₀) hk₀1 hE' x t

end MatrixChaos
