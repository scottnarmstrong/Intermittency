module

public import MatrixChaos.Composition.Law.Jacobian.Back
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.aHat
public import MatrixChaos.Frozen.Defs.bHat
public import MatrixChaos.Frozen.Defs.chatAExp
public import MatrixChaos.Frozen.Defs.euclidNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MatrixChaos.Composition.Law.JacobianG.Clock
import MatrixChaos.Composition.Law.JacobianG.Riemann
import MatrixChaos.Common.Law.Distribution
import MatrixChaos.Frozen.hasLaw_log_norm_brownianSL
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # The law of the limit of the backward Jacobian schemes

Any `L²` limit `L` of the transposed Jacobians of the dyadic backward Euler schemes of `[s, t]`
(`E_{s,t}(x)`, by `tendsto_compEulerBack`) has the law of `𝐅_{γ (t - s)}`, hence the law of
`log |L e|` and the moments of `|L e|` of `𝐅` (`sections/07-pf-composition.tex:3`; for `s = 0`
`identDistrib_compE_brownianSL`, for `s ≤ t` `hasLaw_log_norm_compE`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The Brownian time of a limiting backward Jacobian is the integrated intensity. -/
theorem identDistrib_brownianSL_of_tendstoInL2_jacobian_of_continuous (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q)
    (hC : ∀ i j k l : Fin d, -fderiv ℝ (fun z => fderiv ℝ (fun w => Q w i k) z
      (EuclideanSpace.single l 1)) 0 (EuclideanSpace.single j 1) = chat d i j k l)
    {g : ℝ≥0 → ℝ} (hg : Continuous g) (hg0 : ∀ r, 0 ≤ g r) {s t : ℝ≥0} (hst : s ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) {L : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hL : TendstoInL2 P (fun (n : ℕ) ω =>
      (jacobian (fun y => (compEulerBack W g s t (2 ^ n) ω y : Fin d → ℝ)) x)ᵀ) atTop L)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G' : ℝ≥0 → Ω' → Matrix (Fin d) (Fin d) ℝ} (hG' : IsSlBrownian P' G' (1 / 2) (1 / 2)) :
    IdentDistrib L (brownianSL hG' (∫ r in (s : ℝ)..t, g r.toNNReal).toNNReal) P P' := by
  have := hW.gaussian.isProbabilityMeasure
  obtain ⟨⟨δ, hδ, hstep⟩, hT⟩ := backClock_dyadic g hg hg0 hst
  have h := tendstoInL2_prod_clock_brownianSL hd hG'
    (θ := fun n => backClock g s t (2 ^ n)) (N := fun n => 2 ^ n)
    (fun n => by simp [backClock]) (fun n => backClock_monotone g s t (2 ^ n)) hδ hstep hT
  exact hL.identDistrib h fun n =>
    identDistrib_jacobian_transpose_compEulerBack_steps hd hQ hW hC g hst x (pow_pos two_pos n) hG'

/-- **Law of the limit.** An `L²` limit of the transposed Jacobians of the dyadic backward Euler
schemes of `[s, t]` for `g ≡ γ` has the law of `𝐅_{γ (t - s)}`. -/
theorem identDistrib_brownianSL_of_tendstoInL2_jacobian (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q)
    (hC : ∀ i j k l : Fin d, -fderiv ℝ (fun z => fderiv ℝ (fun w => Q w i k) z
      (EuclideanSpace.single l 1)) 0 (EuclideanSpace.single j 1) = chat d i j k l)
    {γ : ℝ} (hγ : 0 ≤ γ) {s t : ℝ≥0} (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d))
    {L : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hL : TendstoInL2 P (fun (n : ℕ) ω =>
      (jacobian (fun y => (compEulerBack W (fun _ => γ) s t (2 ^ n) ω y : Fin d → ℝ)) x)ᵀ) atTop L)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G' : ℝ≥0 → Ω' → Matrix (Fin d) (Fin d) ℝ} (hG' : IsSlBrownian P' G' (1 / 2) (1 / 2)) :
    IdentDistrib L (brownianSL hG' (Real.toNNReal γ * (t - s))) P P' := by
  have htime : (∫ _r in (s : ℝ)..t, γ).toNNReal = γ.toNNReal * (t - s) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, ← NNReal.coe_sub hst, mul_comm, Real.toNNReal_mul hγ,
      Real.toNNReal_coe]
  simpa only [htime] using
    identDistrib_brownianSL_of_tendstoInL2_jacobian_of_continuous hd hQ hW hC continuous_const
      (fun _ => hγ) hst x hL hG'

/-- A random matrix with the law of `𝐅_T` has the law and the moments of `𝐅_T` for `|𝐅_T e|`. -/
theorem hasLaw_log_norm_of_identDistrib_brownianSL (hd : 2 ≤ d)
    {L : Ω → Matrix (Fin d) (Fin d) ℝ} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {G' : ℝ≥0 → Ω' → Matrix (Fin d) (Fin d) ℝ}
    (hG' : IsSlBrownian P' G' (1 / 2) (1 / 2)) {T : ℝ≥0}
    (hL : IdentDistrib L (brownianSL hG' T) P P') {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) :
    HasLaw (fun ω => Real.log (euclidNorm (L ω *ᵥ e)))
        (gaussianReal (aHat d * T) (Real.toNNReal (bHat d * T))) P ∧
      ∀ p : ℝ, Integrable (fun ω => euclidNorm (L ω *ᵥ e) ^ p) P ∧
        ∫ ω, euclidNorm (L ω *ᵥ e) ^ p ∂P = Real.exp (chatAExp d p * T) := by
  obtain ⟨hlaw, hmom⟩ := hasLaw_log_norm_brownianSL hd hG' he T
  have hmv : Measurable fun M : Matrix (Fin d) (Fin d) ℝ => euclidNorm (M *ᵥ e) :=
    (Real.continuous_sqrt.comp ((continuous_id.matrix_mulVec continuous_const).dotProduct
      (continuous_id.matrix_mulVec continuous_const))).measurable
  refine ⟨(hL.comp hmv.log).symm.hasLaw hlaw, fun p => ?_⟩
  have hp : Measurable fun M : Matrix (Fin d) (Fin d) ℝ => euclidNorm (M *ᵥ e) ^ p := hmv.pow_const p
  obtain ⟨hint, hval⟩ := hmom p
  exact ⟨(hL.comp hp).integrable_iff.2 hint, (hL.comp hp).integral_eq.trans hval⟩

end MatrixChaos
