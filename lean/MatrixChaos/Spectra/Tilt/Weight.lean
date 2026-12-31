module

public import MatrixChaos.Spectra.Flow
import MatrixChaos.Spectra.QR.Algebra
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Covariance

/-! Measurability and Gaussian moments of the tilt at a fixed point (`12-spectra.tex:70`). -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hd : 2 ≤ d} {hv0 : 0 < energyExponent d σS2 β}
  {θ : Fin d → ℝ} {hθ : θ ∈ sumZero d}
  {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hΞm : Measurable Ξ} {hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ}

theorem measurable_tiltWeight (hE' : IsSmoothContVersion hX β E') (t : ℝ≥0) :
    Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) =>
      tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ t p.1 p.2
        (detOneFlow_mul_frame_det_ne_zero hE' hΞ t p.1 p.2)) := by
  have hE := hE'.1.2.2.1 t
  have hframe := hΞm.comp (measurable_snd : Measurable
    (Prod.snd : Ω × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
  have hG : Measurable fun p : Ω × EuclideanSpace ℝ (Fin d) =>
      detOneFlow σS2 σΩ2 β E' t p.1 p.2 * Ξ p.2 := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    simp only [detOneFlow, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.measurable_fun_sum _ fun a _ =>
      ((hE.eval.eval).const_mul _).mul (hframe.eval.eval)
  have hL := measurable_qrLog hG
    (fun p => detOneFlow_mul_frame_det_ne_zero hE' hΞ t p.1 p.2)
  apply Real.measurable_exp.comp
  apply Measurable.sub_const
  exact Finset.measurable_fun_sum _ fun i _ => ((hL.eval (a := i)).sub_const _).const_mul _

theorem tiltRate_eq {v : ℝ} (hv : 0 < v) (hd : 2 ≤ d) (θ : Fin d → ℝ) (hθ : θ ∈ sumZero d) :
    qrRate d hd v hv (tiltPoint d hd v θ hθ) = spectraK d hd v * (θ ⬝ᵥ θ) / 2 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hk : 0 < spectraK d hd v := by
    unfold spectraK
    exact div_pos (mul_pos (by linarith) hv) (mul_pos (by norm_num) (by linarith))
  simp only [qrRate, tiltPoint, add_sub_cancel_left, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  field_simp [hk.ne']

theorem tiltRate_nonneg {v : ℝ} (hv : 0 < v) (hd : 2 ≤ d) (θ : Fin d → ℝ) (hθ : θ ∈ sumZero d) :
    0 ≤ qrRate d hd v hv (tiltPoint d hd v θ hθ) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hk : 0 ≤ spectraK d hd v :=
    div_nonneg (mul_nonneg (by linarith) hv.le) (by linarith)
  have hθθ : 0 ≤ θ ⬝ᵥ θ := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [tiltRate_eq hv hd θ hθ]
  positivity

/-- The Brownian law of the QR logs gives every real moment of the normalized exponential. -/
theorem integral_rpow_tilt_exponential {v : ℝ} (hv : 0 < v) {Y' : ℝ≥0 → Ω → Fin d → ℝ}
    (hL : IsDriftedBrownian Y' (qrDrift d hd v)
      (Matrix.of fun i j => spectraK d hd v * projSumZero d (Pi.single j 1) i) P)
    (t : ℝ≥0) (q : ℝ) :
    let I := qrRate d hd v hv (tiltPoint d hd v θ hθ)
    let w := fun ω => Real.exp (θ ⬝ᵥ (Y' t ω - (t : ℝ) • qrDrift d hd v) - I * t)
    Integrable (fun ω => w ω ^ q) P ∧
      (∫ ω, w ω ^ q ∂P) = Real.exp ((q ^ 2 - q) * I * t) := by
  classical
  intro I w
  let k := spectraK d hd v
  let ℓ := qrDrift d hd v
  let L (i : Fin d) (ω : Ω) := Y' t ω i
  let Y (ω : Ω) := ∑ i, θ i * L i ω
  let m := ∑ i, θ i * ((t : ℝ) * ℓ i)
  have hg := (hL.1.comp_right (fun i : Fin d => (t, i))).comp_left
    (fun i => θ i • ContinuousLinearMap.id ℝ ℝ)
  have hY : HasGaussianLaw Y P := hg.hasGaussianLaw_fun_sum (I := Finset.univ)
  have hLi (i : Fin d) : MemLp (L i) 2 P := (hL.1.hasGaussianLaw_eval (t, i)).memLp_two
  have hm : (∫ ω, Y ω ∂P) = m := by
    rw [show (∫ ω, Y ω ∂P) = ∫ ω, ∑ i, θ i * L i ω ∂P from rfl,
      integral_finsetSum _ (fun i _ => ((hLi i).integrable (by norm_num)).const_mul _)]
    simp_rw [integral_const_mul, show ∀ i, ∫ ω, L i ω ∂P = (t : ℝ) * ℓ i from hL.2.1 t]
    rfl
  have hcov (i j : Fin d) :
      cov[L i, L j; P] = (t : ℝ) * (k * projSumZero d (Pi.single j 1) i) := by
    rw [covariance, hL.2.1 t i, hL.2.1 t j]
    simpa only [inf_idem, min_self, Matrix.of_apply] using hL.2.2.1 t t i j
  have hvar : Var[Y; P] = 2 * I * t := by
    have hmem (i : Fin d) : MemLp (fun ω => θ i * L i ω) 2 P := (hLi i).const_mul _
    rw [← covariance_self hY.aemeasurable, covariance_fun_sum_fun_sum hmem hmem]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right, hcov]
    have hs : ∑ i, θ i = 0 := hθ
    have hproj (j : Fin d) : ∑ i, θ i * projSumZero d (Pi.single j 1) i = θ j := by
      simp only [projSumZero, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs,
        zero_mul, sub_zero, Pi.single_apply, mul_ite, mul_one, mul_zero]
      simp [eq_comm]
    calc
      _ = ∑ i, ∑ j, ((t : ℝ) * k) * (θ j * (θ i * projSumZero d (Pi.single j 1) i)) := by
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = (t : ℝ) * k * (θ ⬝ᵥ θ) := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hproj]
        simp only [dotProduct]
      _ = _ := by
        dsimp only [I, k]
        rw [tiltRate_eq hv]
        ring
  have hLaw : HasLaw Y (gaussianReal m (2 * I * t).toNNReal) P :=
    ⟨hY.aemeasurable, by rw [hY.map_eq_gaussianReal, hm, hvar]⟩
  have hshift : ∀ ω, w ω ^ q = Real.exp (-q * (m + I * t)) * Real.exp (q * Y ω) := by
    intro ω
    rw [show w ω = Real.exp (Y ω - m - I * t) by
      simp only [w, Y, m, L, ℓ, dotProduct, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, mul_sub, Finset.sum_sub_distrib], ← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  have hi := (integrable_exp_mul_gaussianReal (μ := m) (v := (2 * I * t).toNNReal) q)
  have hi' : Integrable (fun ω => Real.exp (q * Y ω)) P :=
    hLaw.integrable_comp hi
  have hnonneg : 0 ≤ 2 * I * (t : ℝ) := hvar ▸ variance_nonneg Y P
  simp_rw [hshift]
  refine ⟨hi'.const_mul _, ?_⟩
  rw [integral_const_mul, show (∫ ω, Real.exp (q * Y ω) ∂P) = mgf Y P q from rfl,
    mgf_gaussianReal hLaw, ← Real.exp_add, Real.coe_toNNReal _ hnonneg]
  congr 1
  ring

end MatrixChaos.Spectra
