module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Exponential tilting at a fixed time (Lemma 9.4)

Source: `sections/09-thin.tex:56`. The lower bounds of Lemma 9.4 change the measure by the density
`exp(Λ_t - κ t)`, `E[exp Λ_t] = exp(κ t)`. If the complement of `E_t` is negligible for the tilted
law and `Λ_t ≤ a t` on `E_t`, then `P[E_t] ≥ exp(-(a - κ + η) t)` for large `t`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace ScalarMultifractal.SigmaOne.Law

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The exponential moments of a real Gaussian variable, as Lebesgue integrals. -/
theorem lintegral_exp_mul_of_hasLaw_gaussianReal {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal μ v) P) (c : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * X ω)) ∂P =
      ENNReal.ofReal (Real.exp (μ * c + v * c ^ 2 / 2)) := by
  have hi : Integrable (fun ω => Real.exp (c * X ω)) P :=
    Integrable.comp_aemeasurable (f := X) (g := fun x => Real.exp (c * x))
      (hX.map_eq ▸ integrable_exp_mul_gaussianReal c) hX.aemeasurable
  rw [← mgf_gaussianReal hX c, mgf,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]

/-- The exponential Chebyshev inequality for the tilted measure. -/
theorem setLIntegral_exp_le {Λ Λ' : Ω → ℝ} {S : Set Ω} {b : ℝ} (hS : MeasurableSet S)
    (h : ∀ ω ∈ S, Λ ω + b ≤ Λ' ω) :
    ∫⁻ ω in S, ENNReal.ofReal (Real.exp (Λ ω)) ∂P ≤
      ENNReal.ofReal (Real.exp (-b)) * ∫⁻ ω, ENNReal.ofReal (Real.exp (Λ' ω)) ∂P := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' hS fun ω hω => ?_).trans (setLIntegral_le_lintegral _ _)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [h ω hω]))

/-- Markov's inequality for the exponential of `Λ`. -/
theorem measure_le_exp_mul_lintegral {Λ : Ω → ℝ} (hΛ : AEMeasurable Λ P) {S : Set Ω} {b : ℝ}
    (h : ∀ ω ∈ S, b ≤ Λ ω) :
    P S ≤ ENNReal.ofReal (Real.exp (-b)) * ∫⁻ ω, ENNReal.ofReal (Real.exp (Λ ω)) ∂P := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine meas_le_lintegral₀ ((Real.measurable_exp.comp_aemeasurable hΛ).ennreal_ofReal.const_mul _)
    fun ω hω => ?_
  rw [Function.comp_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith [h ω hω]))

/-- The lower bound by exponential tilting. -/
theorem eventually_le_measure_of_tilt [IsFiniteMeasure P] {Λ : ℝ≥0 → Ω → ℝ} {E : ℝ≥0 → Set Ω}
    {κ a C δ η : ℝ} (hC0 : 0 ≤ C) (hδ : 0 < δ) (hη : 0 < η)
    (hE : ∀ t, MeasurableSet (E t))
    (hκ : ∀ t : ℝ≥0, ∫⁻ ω, ENNReal.ofReal (Real.exp (Λ t ω)) ∂P = ENNReal.ofReal (Real.exp (κ * t)))
    (ha : ∀ (t : ℝ≥0), ∀ ω ∈ E t, Λ t ω ≤ a * t)
    (hC : ∀ᶠ t : ℝ≥0 in atTop, ∫⁻ ω in (E t)ᶜ, ENNReal.ofReal (Real.exp (Λ t ω)) ∂P ≤
      ENNReal.ofReal (C * Real.exp ((κ - δ) * t))) :
    ∀ᶠ t : ℝ≥0 in atTop, ENNReal.ofReal (Real.exp (-((a - κ + η) * t))) ≤ P (E t) := by
  have hcoe : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  have hlim {c : ℝ} (hc : 0 < c) : Tendsto (fun t : ℝ≥0 => Real.exp (-(c * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hcoe.const_mul_atTop hc)
  have h1 : ∀ᶠ t : ℝ≥0 in atTop, C * Real.exp (-(δ * t)) < 1 / 2 := by
    have := (hlim hδ).const_mul C
    rw [mul_zero] at this
    exact this.eventually_lt_const (by norm_num)
  filter_upwards [hC, h1, (hlim hη).eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)]
    with t hCt h1t h2t
  have hsplit := lintegral_add_compl (μ := P) (fun ω => ENNReal.ofReal (Real.exp (Λ t ω))) (hE t)
  rw [hκ t] at hsplit
  have hin : ∫⁻ ω in E t, ENNReal.ofReal (Real.exp (Λ t ω)) ∂P ≤
      ENNReal.ofReal (Real.exp (a * t)) * P (E t) := by
    refine (setLIntegral_mono' (hE t) fun ω hω => ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (ha t ω hω))).trans_eq ?_
    rw [setLIntegral_const]
  have hreal : Real.exp (κ * t) ≤ Real.exp (a * t) * P.real (E t) +
      C * Real.exp ((κ - δ) * t) := by
    have h := hsplit.symm.le.trans (add_le_add hin hCt)
    rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : Real.exp ((κ - δ) * t) = Real.exp (κ * t) * Real.exp (-(δ * t)) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-((a - κ + η) * t)) * Real.exp (a * t) =
      Real.exp (κ * t) * Real.exp (-(η * t)) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have h3 : Real.exp (κ * t) * (C * Real.exp (-(δ * t)) + Real.exp (-(η * t))) ≤
      Real.exp (κ * t) * 1 :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos (a * t))
  rw [e2]
  rw [e1] at hreal
  linarith

end ScalarMultifractal.SigmaOne.Law
