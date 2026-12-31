module

public import MatrixChaos.Spectra.Flow
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Spectra.Tilt.Weight

/-! Quantitative changes of level, rate, and finite-depth mass between nearby tilts
(`12-spectra.tex:161–163`). -/

public section

open MeasureTheory Matrix Set

namespace MatrixChaos.Spectra

/-- The level changes by at most (2k) times the sup-norm change of the tilt. -/
theorem abs_tiltLevel_sub_le {d : ℕ} [NeZero d] (hd : 2 ≤ d) {v : ℝ} (hv : 0 < v)
    {θ θ' : Fin d → ℝ} (hθ : θ ∈ sumZero d) (hθ' : θ' ∈ sumZero d) :
    |qrLevel d v (tiltPoint d hd v θ hθ) - qrLevel d v (tiltPoint d hd v θ' hθ')| ≤
      2 * spectraK d hd v * ‖θ - θ'‖ := by
  let k := spectraK d hd v
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hk : 0 ≤ k := by
    dsimp only [k, spectraK]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hv.le)
      (mul_nonneg (by norm_num) (by linarith only [hdR]))
  have he : qrLevel d v (tiltPoint d hd v θ hθ) - qrLevel d v (tiltPoint d hd v θ' hθ') =
      -(2 * k) * (θ 0 - θ' 0) := by
    simp only [qrLevel, tiltPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, k]
    ring
  rw [he, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) hk)]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (θ - θ') 0) (by positivity)

/-- The rate is Lipschitz on each bounded set of tilts, with an explicit sup-norm bound. -/
theorem abs_tiltRate_sub_le {d : ℕ} (hd : 2 ≤ d) {v : ℝ} (hv : 0 < v)
    {θ θ' : Fin d → ℝ} (hθ : θ ∈ sumZero d) (hθ' : θ' ∈ sumZero d)
    {R : ℝ} (h₁ : ‖θ‖ ≤ R) (h₂ : ‖θ'‖ ≤ R) :
    |qrRate d hd v hv (tiltPoint d hd v θ hθ) - qrRate d hd v hv (tiltPoint d hd v θ' hθ')| ≤
      spectraK d hd v * d * R * ‖θ - θ'‖ := by
  let k := spectraK d hd v
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hk : 0 ≤ k := by
    dsimp only [k, spectraK]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hv.le)
      (mul_nonneg (by norm_num) (by linarith only [hdR]))
  have he : qrRate d hd v hv (tiltPoint d hd v θ hθ) - qrRate d hd v hv (tiltPoint d hd v θ' hθ') =
      (k / 2) * ∑ i, (θ i - θ' i) * (θ i + θ' i) := by
    rw [tiltRate_eq hv hd θ hθ, tiltRate_eq hv hd θ' hθ']
    simp only [dotProduct, show spectraK d hd v = k from rfl]
    rw [show (∑ i, (θ i - θ' i) * (θ i + θ' i)) = ∑ i, (θ i * θ i - θ' i * θ' i) from
      Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_sub_distrib]
    ring
  rw [he, abs_mul, abs_of_nonneg (div_nonneg hk (by norm_num : (0 : ℝ) ≤ 2))]
  calc
    _ ≤ (k / 2) * ∑ i, |(θ i - θ' i) * (θ i + θ' i)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (div_nonneg hk (by norm_num : (0 : ℝ) ≤ 2))
    _ ≤ (k / 2) * ∑ _i : Fin d, ‖θ - θ'‖ * (2 * R) := by
      gcongr with i
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm (θ - θ') i)
        ((abs_add_le ..).trans (by
          rw [two_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
          exact add_le_add ((norm_le_pi_norm θ i).trans h₁) ((norm_le_pi_norm θ' i).trans h₂)))
        (abs_nonneg _) (norm_nonneg _)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- A pointwise bound on the change of log densities gives the finite-depth mass comparison. -/
theorem integral_tiltExp_le_of_log_comparison {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {f g : S → ℝ} {a : ℝ}
    (hf : Integrable (fun x => Real.exp (f x)) μ)
    (hg : Integrable (fun x => Real.exp (g x)) μ)
    (h : ∀ᵐ x ∂μ, f x - g x ≤ a) :
    (∫ x, Real.exp (f x) ∂μ) ≤ Real.exp a * ∫ x, Real.exp (g x) ∂μ := by
  rw [← integral_const_mul]
  refine integral_mono_ae hf (hg.const_mul _) (h.mono fun x hx => ?_)
  change Real.exp (f x) ≤ Real.exp a * Real.exp (g x)
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [hx]

end MatrixChaos.Spectra
