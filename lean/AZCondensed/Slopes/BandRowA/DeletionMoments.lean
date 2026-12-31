module

public import AZCondensed.Slopes.BandRowA.DeletionIdentity
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-! Spatial averaging and factorization of moments for the single-shell deletion estimates. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.L2Operator

namespace AZCondensed.Slopes

noncomputable section

variable {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Passing from the pointwise single-shell estimate to the spatially
averaged one uses the normalized volume measure in the averaging cell. -/
theorem eLpNorm_spatial_average_le (μ : Measure Ω) (ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : Ω × X → E) (hF : Measurable F) {q : ℝ} (hq : 1 ≤ q) {B : ℝ≥0∞}
    (hB : ∀ x, eLpNorm (fun ω ↦ F (ω, x)) (ENNReal.ofReal q) μ ≤ B) :
    eLpNorm (fun ω ↦ ∫ x, F (ω, x) ∂ν) (ENNReal.ofReal q) μ ≤ B := by
  let a := fun ω ↦ ∫ x, F (ω, x) ∂ν
  have ha : StronglyMeasurable a := hF.stronglyMeasurable.integral_prod_right'
  have hq0 : 0 < q := by linarith
  have hq' : 1 ≤ ENNReal.ofReal q := by
    exact (by simp : (1 : ℝ≥0∞) = ENNReal.ofReal 1) ▸ ENNReal.ofReal_le_ofReal hq
  have hexp : (ENNReal.ofReal q) ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  have hnorm (ω : Ω) : ‖a ω‖ₑ ^ q ≤ ∫⁻ x, ‖F (ω, x)‖ₑ ^ q ∂ν := by
    have hm : Measurable fun x ↦ F (ω, x) := hF.comp (measurable_const.prodMk measurable_id)
    have h := (enorm_integral_le_lintegral_enorm (μ := ν) (fun x ↦ F (ω, x))).trans
      ((eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable).symm.trans_le
        (eLpNorm_le_eLpNorm_of_exponent_le hq'))
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hexp ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le, one_div] at h
    simpa only [ENNReal.rpow_inv_rpow hq0.ne'] using ENNReal.rpow_le_rpow h hq0.le
  have hswap : (∫⁻ ω, ∫⁻ x, ‖F (ω, x)‖ₑ ^ q ∂ν ∂μ) =
      ∫⁻ x, ∫⁻ ω, ‖F (ω, x)‖ₑ ^ q ∂μ ∂ν :=
    lintegral_lintegral_swap (f := fun ω x ↦ ‖F (ω, x)‖ₑ ^ q)
      ((hF.enorm.pow_const q).aemeasurable)
  have hinner (x : X) : (∫⁻ ω, ‖F (ω, x)‖ₑ ^ q ∂μ) ≤ B ^ q := by
    have hm : Measurable fun ω ↦ F (ω, x) := hF.comp (measurable_id.prodMk measurable_const)
    have hx := hB x
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hexp ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le, one_div] at hx
    simpa only [ENNReal.rpow_inv_rpow hq0.ne'] using ENNReal.rpow_le_rpow hx hq0.le
  have hp : (∫⁻ ω, ‖a ω‖ₑ ^ q ∂μ) ≤ B ^ q := calc
    _ ≤ _ := lintegral_mono hnorm
    _ = _ := hswap
    _ ≤ ∫⁻ _ : X, B ^ q ∂ν := lintegral_mono hinner
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hexp ENNReal.ofReal_ne_top ha.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le, one_div]
  simpa only [ENNReal.rpow_rpow_inv hq0.ne'] using ENNReal.rpow_le_rpow hp (inv_nonneg.mpr hq0.le)

/-- The product formula used for the operator-norm majorant of the
difference between the fresh products. -/
theorem eLpNorm_band_row_mul_of_indepFun {μ : Measure Ω} {U V : Ω → ℝ}
    (hU : Measurable U) (hV : Measurable V) (hind : IndepFun U V μ)
    {q : ℝ} (hq : 0 < q) :
    eLpNorm (fun ω ↦ U ω * V ω) (ENNReal.ofReal q) μ =
      eLpNorm U (ENNReal.ofReal q) μ * eLpNorm V (ENNReal.ofReal q) μ := by
  have hUV : Measurable (fun ω ↦ U ω * V ω) := hU.mul hV
  have hexp : (ENNReal.ofReal q) ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hexp ENNReal.ofReal_ne_top hUV.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hexp ENNReal.ofReal_ne_top hU.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hexp ENNReal.ofReal_ne_top hV.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofReal hq.le, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / q)]
  congr 1
  let f : ℝ → ℝ≥0∞ := fun x ↦ ‖x‖ₑ ^ q
  have hf : Measurable f := measurable_enorm.pow_const q
  have he (ω : Ω) : ‖U ω * V ω‖ₑ ^ q = ((f ∘ U) * (f ∘ V)) ω := by
    rw [enorm_mul]
    exact ENNReal.mul_rpow_of_nonneg _ _ hq.le
  simp_rw [he]
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hf.comp hU) (hf.comp hV)
    (hind.comp hf hf)

private theorem eLpNorm_opNorm_mul_le_factorized {d : ℕ} {μ : Measure Ω}
    {U V : Ω → Mat d} (hU : Measurable U) (hV : Measurable V) (hind : IndepFun U V μ)
    {q : ℝ} (hq : 0 < q) :
    eLpNorm (fun ω ↦ matrixOperatorNorm (U ω * V ω)) (ENNReal.ofReal q) μ ≤
      eLpNorm (fun ω ↦ matrixOperatorNorm (U ω)) (ENNReal.ofReal q) μ *
      eLpNorm (fun ω ↦ matrixOperatorNorm (V ω)) (ENNReal.ofReal q) μ := by
  have hnorm : Measurable (fun A : Mat d ↦ matrixOperatorNorm A) := by
    simpa only [matrixOperatorNorm_eq_l2_opNorm] using (continuous_norm.measurable :
      Measurable (fun A : Mat d ↦ ‖A‖))
  have hUm : Measurable (fun ω ↦ matrixOperatorNorm (U ω)) := hnorm.comp hU
  have hVm : Measurable (fun ω ↦ matrixOperatorNorm (V ω)) := hnorm.comp hV
  have hUVm : Measurable (fun ω ↦ matrixOperatorNorm (U ω * V ω)) := hnorm.comp (hU.mul hV)
  exact (eLpNorm_mono_ae_real hUVm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)]
      exact matrixOperatorNorm_mul_le _ _)).trans_eq
    (eLpNorm_band_row_mul_of_indepFun hUm hVm (hind.comp hnorm hnorm) hq)

/-- The factorized moment bound for either shell range, with each factor
represented by the original response or the response to the singleton shell. -/
theorem eLpNorm_topFreshProduct_sub_deleteShell_le_mul {d : ℕ} (M : ABKModel d)
    (z z' : Vec d) (m L c l : ℤ)
    (hcL : c ≤ L) (hLm : L ≤ m) (hz : z ∈ cube 0 (m - 2))
    (hz' : z' ∈ cube z (L - 2)) (hcl : c < l) (hlm : l ≤ m)
    {q : ℝ} (hq : 0 < q) :
    let U := if L < l then freshPairMatrix M z z' L c else freshPairMatrix M 0 z m L
    let V := fun ω : ℤ → ShellField d ↦
      let ωl := Function.update (fun _ : ℤ ↦ ShellField.zero d) l (ω l)
      if L < l then volumeAverageMat (cube z (L - 2)) (freshTensor M 0 m (m - L).toNat ωl)
      else volumeAverageMat (cube z' (c - 2)) (freshTensor M z L (L - c).toNat ωl)
    let μ := M.P.toMeasure
    Measurable U → Measurable V → IndepFun U V μ →
    eLpNorm (fun ω ↦ matrixOperatorNorm
      (topFreshProduct M z z' m L c ω - topFreshProductDeleteShell M z z' m L c l ω))
      (ENNReal.ofReal q) μ ≤
        eLpNorm (fun ω ↦ matrixOperatorNorm (U ω)) (ENNReal.ofReal q) μ *
        eLpNorm (fun ω ↦ matrixOperatorNorm (V ω)) (ENNReal.ofReal q) μ := by
  intro U V μ hU hV hi
  by_cases hl : L < l
  · have he (ω : ℤ → ShellField d) :
        topFreshProduct M z z' m L c ω - topFreshProductDeleteShell M z z' m L c l ω = U ω * V ω := by
      simpa only [U, V, ite_eq_left hl] using topFreshProduct_sub_deleteShell M z z' m L c l
        hcL hLm hz hz' hcl hlm ω
    simp_rw [he]
    exact eLpNorm_opNorm_mul_le_factorized hU hV hi hq
  · have he (ω : ℤ → ShellField d) :
        topFreshProduct M z z' m L c ω - topFreshProductDeleteShell M z z' m L c l ω = V ω * U ω := by
      simpa only [U, V, ite_eq_right hl] using topFreshProduct_sub_deleteShell M z z' m L c l
        hcL hLm hz hz' hcl hlm ω
    simp_rw [he]
    rw [mul_comm]
    exact eLpNorm_opNorm_mul_le_factorized hV hU hi.symm hq

end
end AZCondensed.Slopes
