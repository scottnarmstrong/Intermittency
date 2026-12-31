module

public import MatrixChaos.Composition.Signed.Cond.Smoothing
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.compSigma
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.testMatrix
import MatrixChaos.Composition.Signed.Cond.Cocycle
import MatrixChaos.Composition.Signed.Cond.Conv
import MatrixChaos.Composition.Signed.Cond.Freeze
import MatrixChaos.Composition.Signed.Cond.Ibp

/-! # The conditional expectation of `⟨Φ, M_t⟩` given `𝓕_s`, and its limit

`sections/07-pf-composition.tex:28`: for `t ≥ s`,
`E[⟨Φ, M_t⟩ | 𝓕_s] = -∑_j ∫ Y_s(y)_j (𝖯_{σ_t} (div Φ)_j)(y) dy`, and these converge in `L¹(P)` as `t → ∞`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {γ : ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- For `s ≤ t`: `⟨Φ, M_t⟩` is integrable and `E[⟨Φ, M_t⟩ | 𝓕_s]` is the pairing with the smoothing. -/
theorem condExp_funPairing_compE (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ)
    (Φ : Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) {s t : ℝ≥0}
    (hst : s ≤ t) :
    Integrable (fun ω => funPairing (testMatrix Φ) (compE φ 0 t ω)) P ∧
      P[fun ω => funPairing (testMatrix Φ) (compE φ 0 t ω) | compSigma P W 0 s] =ᵐ[P]
        fun ω => -∑ j, ∫ y, compInvFlow φ 0 s ω y j *
          gaussSmooth (fun x => (jacobian (fun z i => Φ i j z) x).trace) (condSigma Q γ s t) y := by
  have hΦ : ∀ i j, ContDiff ℝ 1 (Φ i j) := fun i j => (Φ i j).contDiff.of_le (by simp)
  have hc : ∀ i j, HasCompactSupport (Φ i j) := fun i j => (Φ i j).hasCompactSupport
  have hΦ' : ∀ j, Continuous (fun x => (jacobian (fun z i => Φ i j z) x).trace) ∧
      HasCompactSupport (fun x => (jacobian (fun z i => Φ i j z) x).trace) :=
    continuous_hasCompactSupport_trace_jacobian hΦ hc
  have hfr := fun j => condExp_integral_compInvFlow_mul hd hQ hW hγ hφ hst (hΦ' j).1 (hΦ' j).2 j
  have hae : (fun ω => funPairing (testMatrix Φ) (compE φ 0 t ω)) =ᵐ[P]
      fun ω => -∑ j, ∫ y, compInvFlow φ 0 s ω y j *
        (jacobian (fun z i => Φ i j z) (φ s t ω y)).trace := by
    filter_upwards [ae_funPairing_compE_eq_neg_integral hd hQ hW hγ hφ Φ,
      ae_all_iff.2 fun j => (hfr j).2.1] with ω h1 h2
    rw [h1 s t hst, integral_finsetSum _ fun j _ => h2 j]
  have hint : Integrable (fun ω => -∑ j, ∫ y, compInvFlow φ 0 s ω y j *
      (jacobian (fun z i => Φ i j z) (φ s t ω y)).trace) P :=
    (integrable_finsetSum _ fun j _ => (hfr j).1).neg
  refine ⟨hint.congr hae.symm, ?_⟩
  have e1 := condExp_congr_ae (m := compSigma P W 0 s) hae
  have e2 := condExp_neg (μ := P) (∑ j, fun ω => ∫ y, compInvFlow φ 0 s ω y j *
      (jacobian (fun z i => Φ i j z) (φ s t ω y)).trace) (compSigma P W 0 s)
  have e3 := condExp_finsetSum (μ := P) (s := Finset.univ) (f := fun j ω => ∫ y, compInvFlow φ 0 s ω y j *
      (jacobian (fun z i => Φ i j z) (φ s t ω y)).trace) (fun j _ => (hfr j).1) (compSigma P W 0 s)
  have e4 : ∀ᵐ ω ∂P, ∀ j, P[fun ω => ∫ y, compInvFlow φ 0 s ω y j *
      (jacobian (fun z i => Φ i j z) (φ s t ω y)).trace | compSigma P W 0 s] ω =
      ∫ y, compInvFlow φ 0 s ω y j * gaussSmooth (fun x => (jacobian (fun z i => Φ i j z) x).trace)
        (condSigma Q γ s t) y := ae_all_iff.2 fun j => (hfr j).2.2
  have hfun : (fun ω => -∑ j, ∫ y, compInvFlow φ 0 s ω y j *
      (jacobian (fun z i => Φ i j z) (φ s t ω y)).trace) = -(∑ j, fun ω => ∫ y,
        compInvFlow φ 0 s ω y j * (jacobian (fun z i => Φ i j z) (φ s t ω y)).trace) := by
    ext ω
    simp [Finset.sum_apply]
  rw [hfun] at e1
  filter_upwards [e1, e2, e3, e4] with ω h1 h2 h3 h4
  simp only [Finset.sum_apply, Pi.neg_apply] at h2 h3
  rw [h1, h2, h3]
  simp [h4]

/-- The smoothed right-hand sides converge in `L¹(P)` as `t → ∞`. -/
theorem tendsto_eLpNorm_neg_sum_compInvFlow_gaussSmooth (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) (hγ : 0 < γ)
    (hφ : IsCompFlow P W (fun _ => γ) φ) (s : ℝ≥0) (D : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (hc : ∀ j, Continuous (D j)) (hs : ∀ j, HasCompactSupport (D j)) :
    Tendsto (fun t : ℝ≥0 => eLpNorm
      ((fun ω => -∑ j, ∫ y, compInvFlow φ 0 s ω y j * gaussSmooth (D j) (condSigma Q γ s t) y) -
        fun ω => -∑ j, ∫ y, compInvFlow φ 0 s ω y j * gaussSmooth (D j)
          (Real.sqrt (1 / 2 * γ * compSigma0Sq Q * Real.exp (-2 * s))) y) 1 P) atTop (𝓝 0) := by
  set σ₀ := Real.sqrt (1 / 2 * γ * compSigma0Sq Q * Real.exp (-2 * (s : ℝ)))
  have hle : ∀ t : ℝ≥0, eLpNorm
      ((fun ω => -∑ j, ∫ y, compInvFlow φ 0 s ω y j * gaussSmooth (D j) (condSigma Q γ s t) y) -
        fun ω => -∑ j, ∫ y, compInvFlow φ 0 s ω y j * gaussSmooth (D j) σ₀ y) 1 P ≤
      ∑ j, eLpNorm ((fun ω => ∫ y, compInvFlow φ 0 s ω y j *
        gaussSmooth (D j) (condSigma Q γ s t) y) - fun ω => ∫ y, compInvFlow φ 0 s ω y j *
          gaussSmooth (D j) σ₀ y) 1 P := fun t => by
    have : ((fun ω => -∑ j, ∫ y, compInvFlow φ 0 s ω y j * gaussSmooth (D j) (condSigma Q γ s t) y) -
        fun ω => -∑ j, ∫ y, compInvFlow φ 0 s ω y j * gaussSmooth (D j) σ₀ y) =
        -∑ j, ((fun ω => ∫ y, compInvFlow φ 0 s ω y j * gaussSmooth (D j) (condSigma Q γ s t) y) -
          fun ω => ∫ y, compInvFlow φ 0 s ω y j * gaussSmooth (D j) σ₀ y) := by
      ext ω
      simp [Finset.sum_apply, Finset.sum_sub_distrib]
      ring
    rw [this, eLpNorm_neg]
    exact eLpNorm_sum_le le_rfl
  have hsum : Tendsto (fun t : ℝ≥0 => ∑ j, eLpNorm ((fun ω => ∫ y, compInvFlow φ 0 s ω y j *
        gaussSmooth (D j) (condSigma Q γ s t) y) - fun ω => ∫ y, compInvFlow φ 0 s ω y j *
          gaussSmooth (D j) σ₀ y) 1 P) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun j _ =>
      tendsto_eLpNorm_integral_compInvFlow_gaussSmooth hd hQ hW hγ hφ s j (hc j) (hs j)
    rwa [Finset.sum_const_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le) hle

end MatrixChaos
