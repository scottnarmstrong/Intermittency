module

public import SpontaneousStochasticity.Compare.Fields
import Mathlib.Analysis.Calculus.MeanValue

/-! # The radial clipping estimate used in difference quotients -/

public section

namespace SpontaneousStochasticity.Compare

open Homogenization Homogenization.Book.Ch02
open scoped Matrix.Norms.Frobenius NNReal

variable {d : ℕ}

private theorem comparisonClip_eq_radial {psi : ℝ → ℝ} {rho : ℝ} (A : Mat d) :
    comparisonClip psi rho A = psi (‖A‖ / rho) • A := by
  rw [comparisonClip, matrixFrobeniusNorm_eq_matNorm, matNorm_eq_norm]

private theorem comparisonClip_norm_sub_le_of_le {psi : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho)
    {L : ℝ≥0} (hL : LipschitzWith L psi)
    (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1) (hzero : ∀ t ≥ 1, psi t = 0)
    (A B : Mat d) (hBA : ‖B‖ ≤ ‖A‖) :
    ‖comparisonClip psi rho A - comparisonClip psi rho B‖ ≤ (1 + (L : ℝ)) * ‖A - B‖ := by
  rw [comparisonClip_eq_radial, comparisonClip_eq_radial]
  let a := psi (‖A‖ / rho)
  let b := psi (‖B‖ / rho)
  change ‖a • A - b • B‖ ≤ _
  by_cases hB : rho ≤ ‖B‖
  · have ha : a = 0 := hzero _ ((one_le_div hrho).2 (hB.trans hBA))
    have hb : b = 0 := hzero _ ((one_le_div hrho).2 hB)
    rw [ha, hb, zero_smul, zero_smul, sub_self, norm_zero]
    positivity
  · have ha : a ∈ Set.Icc (0 : ℝ) 1 := hpsi _ (div_nonneg (norm_nonneg A) hrho.le)
    have hdiff : |a - b| ≤ (L : ℝ) * (‖A - B‖ / rho) := by
      calc
        |a - b| ≤ (L : ℝ) * |‖A‖ / rho - ‖B‖ / rho| := hL.norm_sub_le _ _
        _ = (L : ℝ) * (|‖A‖ - ‖B‖| / rho) := by
          rw [← sub_div, abs_div, abs_of_pos hrho]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (abs_norm_sub_norm_le A B) hrho.le) L.coe_nonneg
    have h_prod : |a - b| * ‖B‖ ≤ (L : ℝ) * ‖A - B‖ := by
      refine (mul_le_mul hdiff (le_of_not_ge hB) (norm_nonneg B)
        (mul_nonneg L.coe_nonneg (div_nonneg (norm_nonneg _) hrho.le))).trans_eq ?_
      rw [mul_assoc, div_mul_cancel₀ _ hrho.ne']
    have hsplit : a • A - b • B = a • (A - B) + (a - b) • B := by
      rw [smul_sub, sub_smul]
      abel
    calc
      ‖a • A - b • B‖ ≤ ‖a • (A - B)‖ + ‖(a - b) • B‖ := hsplit ▸ norm_add_le _ _
      _ ≤ ‖A - B‖ + (L : ℝ) * ‖A - B‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.1, Real.norm_eq_abs]
        exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) ha.2) h_prod
      _ = _ := by ring

/-- Clipping is Lipschitz in the Frobenius norm, uniformly in the clipping
radius, with the factor used in the paper's derivative estimate. -/
theorem comparisonClip_lipschitzWith {psi : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho)
    {L : ℝ≥0} (hL : LipschitzWith L psi)
    (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1) (hzero : ∀ t ≥ 1, psi t = 0) :
    LipschitzWith (1 + L) (comparisonClip (d := d) psi rho) := by
  apply LipschitzWith.of_dist_le_mul
  intro A B
  simp only [dist_eq_norm, NNReal.coe_add, NNReal.coe_one]
  rcases le_total ‖B‖ ‖A‖ with h | h
  · exact comparisonClip_norm_sub_le_of_le hrho hL hpsi hzero A B h
  · rw [norm_sub_rev (comparisonClip psi rho A), norm_sub_rev A]
    exact comparisonClip_norm_sub_le_of_le hrho hL hpsi hzero B A h

end SpontaneousStochasticity.Compare
