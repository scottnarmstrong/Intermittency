module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.compSigma0Sq
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.compSigma
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.IsCompLimit
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.matPairing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import MatrixChaos.Composition.Signed.Cond.Identify
import MatrixChaos.Composition.Signed.Cond.Ibp
import MatrixChaos.Composition.Signed.Cond.Limit
import MatrixChaos.Composition.Signed.Cond.Main

/-! Proof of `MatrixChaos.condExp_matPairing_compLimit` (Proposition 3.4(iii),
`sections/07-pf-composition.tex:28`): `E[⟨Φ, M^comp⟩ | 𝓕_s] = ⟨𝖯_τ Φ, E_s⟩` almost surely. The
conditional expectation of `⟨Φ, M_t⟩` is computed at finite times by freezing, and passes to the
limit `t → ∞` in `L¹`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Proposition 3.4(iii), (e.comp.cond). -/
theorem condExp_matPairing_compLimit (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {γ : ℝ} (hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ)
    {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤} (hM : IsCompLimit P φ M) {s : ℝ≥0} (_hs : 0 < s)
    (Φ : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    condExp (compSigma P W 0 s) P (fun ω => matPairing Φ (M ω)) =ᵐ[P] fun ω =>
      funPairing
        (fun y => Matrix.of fun i j => ∫ z, Φ i j
          (y + Real.sqrt (1 / 2 * γ * compSigma0Sq Q * Real.exp (-2 * s)) • z)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d))))
        (compE φ 0 s ω) := by
  have hΦ : ∀ i j, ContDiff ℝ 1 (Φ i j) := fun i j => (Φ i j).contDiff.of_le (by simp)
  have hc : ∀ i j, HasCompactSupport (Φ i j) := fun i j => (Φ i j).hasCompactSupport
  have hD : ∀ j, Continuous (fun x => (jacobian (fun z i => Φ i j z) x).trace) ∧
      HasCompactSupport (fun x => (jacobian (fun z i => Φ i j z) x).trace) :=
    continuous_hasCompactSupport_trace_jacobian hΦ hc
  have hF : Integrable (fun ω => matPairing Φ (M ω)) P := (hM.2 Φ).1.integrable one_le_two
  have hL2 := (hM.2 Φ).2
  have hmain := fun t (ht : s ≤ t) => condExp_funPairing_compE hd hQ hW hγ hφ Φ ht
  have hlim := condExp_ae_eq_of_tendsto_eLpNorm_one (𝒢 := compSigma P W 0 s) (l := atTop)
    (Ft := fun t ω => funPairing (testMatrix Φ) (compE φ 0 t ω))
    (Gt := fun t ω => -∑ j, ∫ y, compInvFlow φ 0 s ω y j *
      gaussSmooth (fun x => (jacobian (fun z i => Φ i j z) x).trace) (condSigma Q γ s t) y)
    (G := fun ω => -∑ j, ∫ y, compInvFlow φ 0 s ω y j *
      gaussSmooth (fun x => (jacobian (fun z i => Φ i j z) x).trace)
        (Real.sqrt (1 / 2 * γ * compSigma0Sq Q * Real.exp (-2 * s))) y) hF
    ((eventually_ge_atTop s).mono fun t ht => (hmain t ht).1)
    ((eventually_ge_atTop s).mono fun t ht => (hmain t ht).2) ?_
    (tendsto_eLpNorm_neg_sum_compInvFlow_gaussSmooth hd hQ hW hγ hφ s _
      (fun j => (hD j).1) fun j => (hD j).2)
  · refine hlim.trans ?_
    filter_upwards [ae_funPairing_gaussSmooth_compE hd hQ hW hγ hφ s hΦ hc
      (σ := Real.sqrt (1 / 2 * γ * compSigma0Sq Q * Real.exp (-2 * s))) (Real.sqrt_nonneg _)]
      with ω h
    exact h.symm
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL2
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [] with t
    exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)

end MatrixChaos.Provider
