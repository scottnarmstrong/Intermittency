module

public import SpontaneousStochasticity.Fractional.BesselNorm
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The Fourier side of a directional derivative, and its `H^{-1}` bound

Adapted from the SpontaneousStochasticity library:
`SpontaneousStochasticity/CurrentOperatorLimit/FourierGradient.lean` (`fourier_directional_derivative_ae`), shortened.

If `u, g ∈ L²(E)` and `∂_m u = g` in the sense of tempered distributions, then
`𝓕 g = 2π i ⟨x, m⟩ 𝓕 u` almost everywhere, hence `‖g‖_{H^{-1}} ≤ 2π ‖m‖ ‖u‖_{L²}` (Mathlib's
Fourier normalisation, in which the symbol of `∂_m` is `2π i ⟨x, m⟩`).
-/

public section

namespace IntermittentField

open MeasureTheory TemperedDistribution FourierTransform
open scoped ENNReal SchwartzMap LineDeriv Real InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Fourier transform of a directional derivative in `L²` is the product with `2π i ⟨x, m⟩`. -/
theorem ivneg_fourier_lineDeriv_ae (u g : Lp ℂ 2 (volume : Measure E)) (m : E)
    (h : ∂_{m} (u : 𝓢'(E, ℂ)) = g) :
    ∀ᵐ x ∂(volume : Measure E), (𝓕 g) x =
      ((2 * (Real.pi : ℂ) * Complex.I) * Complex.ofReal (inner ℝ x m)) * (𝓕 u) x := by
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  let a : E → ℂ := fun x => Complex.ofReal (inner ℝ x m)
  have ha : a.HasTemperateGrowth := by dsimp only [a]; fun_prop
  have hca : (c • a).HasTemperateGrowth := (Function.HasTemperateGrowth.const c).smul ha
  have he : ((𝓕 g : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      smulLeftCLM ℂ (c • a) ((𝓕 u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [smulLeftCLM_smul ha, ← Lp.fourier_toTemperedDistribution_eq,
      ← Lp.fourier_toTemperedDistribution_eq, ← h, fourier_lineDerivOp_eq]
    rfl
  change ∀ᵐ x ∂(volume : Measure E), (𝓕 g) x = (c • a) x * (𝓕 u) x
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 g)).locallyIntegrable (by norm_num))
    (LocallyIntegrable.continuous_mul hca.1.continuous
      ((Lp.memLp (𝓕 u)).locallyIntegrable (by norm_num)))
  · intro test ht htest
    let ψ := htest.comp_left (show Complex.ofRealCLM 0 = 0 from map_zero _)
    have hψ : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ test) :=
      Complex.ofRealCLM.contDiff.comp ht
    let φ := ψ.toSchwartzMap hψ
    have H := congrArg (fun T : 𝓢'(E, ℂ) => T φ) he
    simp only [Lp.toTemperedDistribution_apply, smulLeftCLM_apply_apply,
      SchwartzMap.smulLeftCLM_apply_apply hca, smul_eq_mul] at H
    simpa only [show (φ : E → ℂ) = Complex.ofRealCLM ∘ test from rfl, Function.comp_apply,
      Complex.ofRealCLM_apply, Complex.real_smul, ← mul_assoc, mul_left_comm, mul_comm] using H

/-- `‖∂_m u‖_{H^{-1}} ≤ 2π ‖m‖ ‖u‖_{L²}`: the negative Bessel representative of a directional
derivative of an `L²` function exists with this bound. -/
theorem ivneg_lineDeriv_negOne (u g : Lp ℂ 2 (volume : Measure E)) (m : E)
    (h : ∂_{m} (u : 𝓢'(E, ℂ)) = g) :
    ∃ v : Lp ℂ 2 (volume : Measure E), besselPotential E ℂ (-1) (g : 𝓢'(E, ℂ)) = v ∧
      ‖v‖ ≤ 2 * Real.pi * ‖m‖ * ‖u‖ := by
  have hC : 0 ≤ 2 * Real.pi * ‖m‖ * ‖u‖ := by positivity
  refine (SpontaneousStochasticity.Fractional.exists_besselPotential_eq_lp_norm_le_iff (-1) g hC).2 ?_
  have hu : (∫⁻ x, ‖(𝓕 u) x‖ₑ ^ (2 : ℕ)) = ENNReal.ofReal ‖u‖ ^ (2 : ℕ) := by
    rw [SpontaneousStochasticity.Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _
      (Lp.aestronglyMeasurable (𝓕 u)), ← Lp.enorm_def, ← ofReal_norm, Lp.norm_fourier_eq]
  calc _ ≤ ∫⁻ x, ENNReal.ofReal (2 * Real.pi * ‖m‖) ^ 2 * ‖(𝓕 u) x‖ₑ ^ (2 : ℕ) := ?_
    _ = _ := by
      rw [lintegral_const_mul' _ _ (by finiteness), hu, ← mul_pow,
        ← ENNReal.ofReal_mul (by positivity)]
  refine lintegral_mono_ae ?_
  filter_upwards [ivneg_fourier_lineDeriv_ae u g m h] with x hx
  rw [hx, enorm_mul, mul_pow, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  have hn : ‖(2 * (Real.pi : ℂ) * Complex.I) * Complex.ofReal (inner ℝ x m)‖ₑ =
      ENNReal.ofReal (2 * Real.pi * |(inner ℝ x m : ℝ)|) := by
    rw [← ofReal_norm, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_one,
      Real.norm_eq_abs]
  rw [hn, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (inner ℝ x m : ℝ) ^ 2 ≤ ‖m‖ ^ 2 * (1 + ‖x‖ ^ 2) := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x m) 2).trans ?_
    nlinarith [sq_nonneg ‖m‖, sq_nonneg ‖x‖, sq_nonneg (‖x‖ * ‖m‖)]
  have hp : 0 < (1 + ‖x‖ ^ 2 : ℝ) := by positivity
  rw [Real.rpow_neg_one, mul_pow, mul_pow, sq_abs, inv_mul_le_iff₀ hp]
  have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 2 ^ 2 * Real.pi ^ 2)
  nlinarith [this]
