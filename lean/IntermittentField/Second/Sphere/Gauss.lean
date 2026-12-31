module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Gaussian moments on `ℝ^d` (`sections/10-second.tex:134-138`)

`scsph_gauss_prod`: `∫ ∏_k x_k^{2 m_k} e^{-|x|²} dx = ∏_k Γ(m_k + 1/2)`, and the radial moments
`scsph_gauss_radial`: `∫ |x|^{2n} e^{-|x|²} dx = c_d · Γ(d/2 + n)` with `c_d` independent of `n`.
-/

public section

open MeasureTheory Set Real Module

namespace IntermittentField

variable {d : ℕ}

private theorem scsph_gamma_half (N : ℕ) :
    ∫ y in Ioi (0 : ℝ), y ^ N * exp (-y ^ 2) = Gamma ((N + 1) / 2) / 2 := by
  have := integral_rpow_mul_exp_neg_rpow (p := 2) (q := N) two_pos (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  simp only [rpow_natCast, rpow_two] at this
  rw [this]; ring

private theorem scsph_integrableOn (N : ℕ) :
    IntegrableOn (fun y : ℝ => y ^ N * exp (-y ^ 2)) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_rpow (p := 2) (s := N) (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) two_pos
  simpa only [rpow_natCast, rpow_two] using this

/-- The one-dimensional Gaussian moments: `∫ t^{2m} e^{-t²} dt = Γ(m + 1/2)`. -/
theorem scsph_gauss_one (m : ℕ) : ∫ t : ℝ, t ^ (2 * m) * exp (-t ^ 2) = Gamma (m + 1 / 2) := by
  have h := integral_comp_abs (f := fun x : ℝ => x ^ (2 * m) * exp (-x ^ 2))
  simp only [pow_mul, sq_abs] at h
  simp only [← pow_mul] at h
  rw [h, scsph_gamma_half]
  rw [show ((2 * m : ℕ) + 1 : ℝ) / 2 = m + 1 / 2 by push_cast; ring]
  ring

/-- `∫ ∏_k x_k^{2 m_k} e^{-|x|²} dx = ∏_k Γ(m_k + 1/2)` on `ℝ^d`. -/
theorem scsph_gauss_prod (m : Fin d → ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin d), (∏ k, x k ^ (2 * m k)) * exp (-‖x‖ ^ 2) =
      ∏ k, Gamma (m k + 1 / 2) := by
  have e : ∀ x : EuclideanSpace ℝ (Fin d), (∏ k, x k ^ (2 * m k)) * exp (-‖x‖ ^ 2) =
      ∏ k, ((fun t : ℝ => t ^ (2 * m k) * exp (-t ^ 2)) (x k)) := fun x => by
    simp only [Finset.prod_mul_distrib, ← Real.exp_sum, EuclideanSpace.real_norm_sq_eq,
      Finset.sum_neg_distrib]
  rw [funext e]
  refine Eq.trans ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp'
    (fun y : Fin d → ℝ => ∏ k, ((fun t : ℝ => t ^ (2 * m k) * exp (-t ^ 2)) (y k)))) ?_
  rw [integral_fintype_prod_volume_eq_prod (fun k (t : ℝ) => t ^ (2 * m k) * exp (-t ^ 2))]
  exact Finset.prod_congr rfl fun k _ => scsph_gauss_one (m k)

/-- The radial moments: `∫ |x|^{2n} e^{-|x|²} dx = (d · vol B₁) · Γ(d/2 + n) / 2` for `d > 0`. -/
theorem scsph_gauss_radial (hd : 0 < d) (n : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ (2 * n) * exp (-‖x‖ ^ 2)) ∧
    ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ (2 * n) * exp (-‖x‖ ^ 2) =
      d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) *
        (Gamma (d / 2 + n) / 2) := by
  have : NeZero d := ⟨hd.ne'⟩
  have hfr : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  have key : ∀ y : ℝ, y ^ (d - 1) • (y ^ (2 * n) * exp (-y ^ 2)) =
      y ^ (d - 1 + 2 * n) * exp (-y ^ 2) := fun y => by rw [smul_eq_mul, pow_add]; ring
  refine ⟨?_, ?_⟩
  · rw [integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d))) (f := fun y : ℝ => y ^ (2 * n) * exp (-y ^ 2)), hfr]
    simp_rw [key]
    exact scsph_integrableOn _
  · rw [integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d))) (fun y : ℝ => y ^ (2 * n) * exp (-y ^ 2)), hfr]
    simp_rw [key]
    rw [scsph_gamma_half, nsmul_eq_mul, smul_eq_mul]
    rw [show ((d - 1 + 2 * n : ℕ) + 1 : ℝ) / 2 = d / 2 + n by
      rw [Nat.cast_add, Nat.cast_sub hd, Nat.cast_mul]; push_cast; ring]
    ring

end IntermittentField
