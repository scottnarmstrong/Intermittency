module

public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Matrix.MeasurableSpace
import Algsuperdiff.Assumptions.ShellField.J2Observable

/-! Weighted Cauchy–Schwarz for the matrix pairing in the band covariance. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

namespace AZCondensed.Slopes

noncomputable section

private theorem abs_frobenius_pairing_le {d : ℕ} (X Y : Mat d) :
    |∑ i : Fin d, ∑ j : Fin d, X i j * Y i j| ≤ (d : ℝ) ^ 2 * ‖X‖ * ‖Y‖ := by
  have he (A : Mat d) (i j : Fin d) : |A i j| ≤ ‖A‖ := by
    rw [← matrixOperatorNorm_eq_l2_opNorm]
    exact abs_entry_le_matrixOperatorNorm A i j
  calc
    _ ≤ ∑ i : Fin d, |∑ j : Fin d, X i j * Y i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |X i j * Y i j| :=
      Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d, ∑ _ : Fin d, ‖X‖ * ‖Y‖ := Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (he X i j) (he Y i j) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- A weighted second moment of one factor and a first moment of the
other control the signed matrix pairing when the latter factor is
pointwise bounded by the weight times the normalization. -/
theorem integral_frobenius_pairing_le_weighted {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (μ : Measure Ω) (D Q : Ω → Mat d) (hD : AEMeasurable D μ) (hQ : AEMeasurable Q μ)
    (W : Ω → ℝ) (s B F : ℝ) (hs : 0 ≤ s) (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hpt : ∀ ω, ‖Q ω‖ ≤ W ω * s)
    (h₂ : (∫⁻ ω, ENNReal.ofReal (W ω) * (ENNReal.ofReal ‖D ω‖) ^ (2 : ℝ) ∂μ) ^
      (1 / 2 : ℝ) ≤ ENNReal.ofReal B)
    (h₁ : (∫⁻ ω, ENNReal.ofReal ‖Q ω‖ ∂μ) ≤ ENNReal.ofReal F * ENNReal.ofReal s) :
    let V (ω : Ω) := ∑ i : Fin d, ∑ j : Fin d, D ω i j * Q ω i j
    Integrable V μ ∧ |∫ ω, V ω ∂μ| ≤ (d : ℝ) ^ 2 * B * Real.sqrt F * s := by
  intro V
  let X (ω : Ω) := ENNReal.ofReal ‖D ω‖
  let Y (ω : Ω) := ENNReal.ofReal ‖Q ω‖
  let r : ℝ := 1 / 2
  have hnorm : Measurable (fun A : Mat d ↦ ‖A‖) := by
    simp_rw [← matrixOperatorNorm_eq_l2_opNorm]
    exact ShellField.continuous_matrixOperatorNorm.measurable
  have hX : AEMeasurable X μ := hnorm.ennreal_ofReal.comp_aemeasurable hD
  have hY : AEMeasurable Y μ := hnorm.ennreal_ofReal.comp_aemeasurable hQ
  have hpt' (ω : Ω) : Y ω ≤ ENNReal.ofReal (W ω) * ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_mul' hs]
    exact ENNReal.ofReal_le_ofReal (hpt ω)
  have hy2 (ω : Ω) : (Y ω ^ r) ^ (2 : ℝ) = Y ω := by
    rw [← ENNReal.rpow_mul, show r * 2 = 1 by norm_num [r], ENNReal.rpow_one]
  have hMoment : (∫⁻ ω, (X ω * Y ω ^ r) ^ (2 : ℝ) ∂μ) ≤
      ENNReal.ofReal s * (∫⁻ ω, ENNReal.ofReal (W ω) * X ω ^ (2 : ℝ) ∂μ) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro ω
    change (X ω * Y ω ^ r) ^ (2 : ℝ) ≤ ENNReal.ofReal s * (ENNReal.ofReal (W ω) * X ω ^ (2 : ℝ))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), hy2]
    exact (mul_le_mul' le_rfl (hpt' ω)).trans_eq (by ac_rfl)
  have hprod : (∫⁻ ω, X ω * Y ω ∂μ) ≤
      ENNReal.ofReal ((B * Real.sqrt F) * s) := by
    have hc := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
      (show (2 : ℝ).HolderConjugate 2 from Real.holderConjugate_iff.mpr (by norm_num))
      (hX.mul (hY.pow_const r)) (hY.pow_const r)
    have hxy (ω : Ω) : (X ω * Y ω ^ r) * Y ω ^ r = X ω * Y ω := by
      rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg r r (by norm_num [r]) (by norm_num [r]),
        show r + r = 1 by norm_num [r], ENNReal.rpow_one]
    simp only [Pi.mul_apply, hxy, hy2] at hc
    change _ ≤ (∫⁻ ω, (X ω * Y ω ^ r) ^ (2 : ℝ) ∂μ) ^ r * (∫⁻ ω, Y ω ∂μ) ^ r at hc
    have hr : 0 ≤ r := by norm_num [r]
    have hA := ENNReal.rpow_le_rpow hMoment hr
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr] at hA
    have hR := ENNReal.rpow_le_rpow h₁ hr
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr] at hR
    refine hc.trans ((mul_le_mul' (hA.trans (mul_le_mul' le_rfl h₂)) hR).trans_eq ?_)
    rw [show (ENNReal.ofReal s ^ r * ENNReal.ofReal B) *
        (ENNReal.ofReal F ^ r * ENNReal.ofReal s ^ r) =
          ENNReal.ofReal B * ENNReal.ofReal F ^ r * (ENNReal.ofReal s ^ r * ENNReal.ofReal s ^ r) by ac_rfl,
      ← ENNReal.rpow_add_of_nonneg r r hr hr, show r + r = 1 by norm_num [r], ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hF hr, show F ^ r = Real.sqrt F from (Real.sqrt_eq_rpow F).symm,
      ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul (mul_nonneg hB (Real.sqrt_nonneg _))]
  have hN : (∫⁻ ω, ENNReal.ofReal |V ω| ∂μ) ≤
      ENNReal.ofReal ((d : ℝ) ^ 2 * B * Real.sqrt F * s) := by
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal ((d : ℝ) ^ 2) * (X ω * Y ω) ∂μ := by
        refine lintegral_mono fun ω ↦ ?_
        change ENNReal.ofReal |V ω| ≤ ENNReal.ofReal ((d : ℝ) ^ 2) *
          (ENNReal.ofReal ‖D ω‖ * ENNReal.ofReal ‖Q ω‖)
        rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal ((abs_frobenius_pairing_le (D ω) (Q ω)).trans_eq (by ring))
      _ = ENNReal.ofReal ((d : ℝ) ^ 2) * (∫⁻ ω, X ω * Y ω ∂μ) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := (mul_le_mul' le_rfl hprod).trans_eq (by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (d : ℝ) ^ 2)]
        congr 1
        ring)
  have hV : AEMeasurable V μ := by
    have hcoord (i j : Fin d) : Measurable (fun A : Mat d ↦ A i j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply i)
    exact Finset.aemeasurable_fun_sum _ fun i _ ↦ Finset.aemeasurable_fun_sum _ fun j _ ↦
      ((hcoord i j).comp_aemeasurable hD).mul ((hcoord i j).comp_aemeasurable hQ)
  have hI : Integrable V μ := ⟨hV.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).2
    (by simpa only [Real.norm_eq_abs] using hN.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hI, (norm_integral_le_integral_norm V).trans ?_⟩
  have hh : (∫⁻ ω, ENNReal.ofReal ‖V ω‖ ∂μ) ≤ ENNReal.ofReal ((d : ℝ) ^ 2 * B * Real.sqrt F * s) := by
    simpa only [Real.norm_eq_abs] using hN
  rw [← ofReal_integral_eq_lintegral_ofReal hI.norm (ae_of_all _ fun _ ↦ norm_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hh
  exact hh

end

end AZCondensed.Slopes
