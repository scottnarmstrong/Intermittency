module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Spectra.Flow
public import ScalarMultifractal.Frozen.Defs.qrDrift
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Covariance
import ScalarMultifractal.QR.Law.Marginals
import ScalarMultifractal.SigmaOne.Law.Tilting

/-! # Exponential moments of the log-diagonal (Lemma 9.4)

Source: `sections/09-thin.tex:24-34, 56`. By Lemma 9.2 at a fixed time, `θ · λ(t)` is Gaussian with
mean `t θ · ℓ` and variance `t k |P_Π θ|²`. -/

public section

open MeasureTheory ProbabilityTheory Matrix MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal.SigmaOne.Law

variable {d : ℕ}

/-- The exponent of the exponential moments of the log-diagonal:
`θ · ℓ + (k/2) |P_Π θ|²`, `k = d / ((d - 1)(d + 2))`. -/
@[expose] noncomputable def logDiagExponent (hd : 2 ≤ d) (θ : Fin d → ℝ) : ℝ :=
  θ ⬝ᵥ ScalarMultifractal.qrDrift d hd +
    (d : ℝ) / (((d : ℝ) - 1) * (d + 2)) / 2 * (θ ⬝ᵥ θ - (∑ i, θ i) ^ 2 / d)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H V : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- `E[exp(θ · λ(t))] = exp(t (θ · ℓ + (k/2) |P_Π θ|²))`. -/
theorem lintegral_exp_dotProduct_qrLog (hd : 2 ≤ d) (hH : IsSlBrownian P H (1 / 2) (1 / 2))
    (hVm : ∀ t, Measurable (V t)) (hV : ∀ t, V t =ᵐ[P] leftBrownian hH 1 t)
    (hdet : ∀ t ω, (V t ω).det ≠ 0) (t : ℝ≥0) (θ : Fin d → ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ ⬝ᵥ qrLog (V t ω) (hdet t ω))) ∂P =
      ENNReal.ofReal (Real.exp (logDiagExponent hd θ * t)) := by
  obtain ⟨hL, hm, hc⟩ := QR.Law.hasGaussianLaw_qrLog hd hH hVm hV hdet t
  let L : Ω → Fin d → ℝ := fun ω => qrLog (V t ω) (hdet t ω)
  have hLi (i : Fin d) : HasGaussianLaw (fun ω => L ω i) P :=
    hL.map_fun (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)
  have hX : HasGaussianLaw (fun ω => θ ⬝ᵥ L ω) P := by
    have h := hL.map_fun (∑ i, θ i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)
    refine h.congr (ae_of_all _ fun ω => ?_)
    simp [dotProduct, L]
  have hmean : ∫ ω, θ ⬝ᵥ L ω ∂P = t * (θ ⬝ᵥ ScalarMultifractal.qrDrift d hd) := by
    simp only [dotProduct]
    rw [integral_finsetSum _ fun i _ => (hLi i).integrable.const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, hm i]
    ring
  have hvar : Var[fun ω => θ ⬝ᵥ L ω; P] =
      t * ((d : ℝ) / (((d : ℝ) - 1) * (d + 2)) * (θ ⬝ᵥ θ - (∑ i, θ i) ^ 2 / d)) := by
    have hterm (i : Fin d) : MemLp (fun ω => θ i * L ω i) 2 P := (hLi i).memLp_two.const_mul _
    rw [← covariance_self hX.aemeasurable]
    simp only [dotProduct]
    rw [covariance_fun_sum_fun_sum hterm hterm]
    simp only [covariance_const_mul_left, covariance_const_mul_right]
    have hp (i j : Fin d) : projSumZero d (Pi.single j 1) i =
        (if i = j then (1 : ℝ) else 0) - 1 / d := by
      simp [projSumZero, Pi.single_apply]
    have hinner (i : Fin d) : ∑ j, θ j * (θ i * cov[fun ω => L ω i, fun ω => L ω j; P]) =
        t * ((d : ℝ) / (((d : ℝ) - 1) * (d + 2))) * (θ i * θ i - θ i * (∑ j, θ j) / d) := by
      have h1 : ∑ j, θ j * (if i = j then (1 : ℝ) else 0) = θ i := by simp
      simp only [L, hc, hp]
      calc _ = t * ((d : ℝ) / (((d : ℝ) - 1) * (d + 2))) * (θ i *
            (∑ j, θ j * (if i = j then (1 : ℝ) else 0)) - θ i * (∑ j, θ j) / d) := by
            simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by rw [h1]
    rw [Finset.sum_congr rfl fun i _ => hinner i, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_div, ← Finset.sum_mul]
    ring
  have h := lintegral_exp_mul_of_hasLaw_gaussianReal ⟨hX.aemeasurable, hX.map_eq_gaussianReal⟩ 1
  simp only [one_mul] at h
  rw [h, Real.coe_toNNReal _ (variance_nonneg _ _), hmean, hvar, logDiagExponent]
  congr 2
  ring

end ScalarMultifractal.SigmaOne.Law
