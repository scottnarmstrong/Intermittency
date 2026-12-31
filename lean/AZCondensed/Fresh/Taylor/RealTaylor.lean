module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Defs
import AZCondensed.Fresh.Real.Binomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! # Comparison of real moments -/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace AZCondensed.Fresh.RealMoment

private theorem taylor_norm_rpow_sub_le {E : Type*} [NormedAddCommGroup E]
    {p R : ℝ} (hp : 2 ≤ p) (a b : E) (h : max ‖a‖ ‖b‖ ≤ R) :
    |‖a‖ ^ p - ‖b‖ ^ p| ≤ p * R ^ (p - 1) * ‖a - b‖ := by
  have ha : ‖a‖ ∈ Set.Icc (0 : ℝ) R := ⟨norm_nonneg _, (le_max_left _ _).trans h⟩
  have hb : ‖b‖ ∈ Set.Icc (0 : ℝ) R := ⟨norm_nonneg _, (le_max_right _ _).trans h⟩
  have hd (x : ℝ) (_hx : x ∈ Set.Icc (0 : ℝ) R) :
      HasDerivWithinAt (fun t : ℝ => t ^ p) (p * x ^ (p - 1)) (Set.Icc 0 R) x :=
    (Real.hasDerivAt_rpow_const (Or.inr (by linarith))).hasDerivWithinAt
  have hbound (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) R) :
      ‖p * x ^ (p - 1)‖ ≤ p * R ^ (p - 1) := by
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hx.1 _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hx.2 (by linarith)) (by linarith)
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound
    (convex_Icc 0 R) hb ha
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le a b)
    (mul_nonneg (by linarith) (Real.rpow_nonneg (ha.1.trans ha.2) _)))

/-- Lemma 4.4. -/
theorem integral_real_moments_comparison (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ) (Z : Ω → F),
      2 ≤ p → AEStronglyMeasurable Z μ →
      (∀ q : ℕ, 1 ≤ q → q ≤ ⌈3 * p⌉₊ →
        eLpNorm Z (q : ℝ≥0∞) μ ≤ ENNReal.ofReal (K * Real.sqrt q / p)) →
      (Integrable (fun ω ↦ (1 + ‖Z ω‖) ^ (3 * p)) μ ∧
        (∫ ω, (1 + ‖Z ω‖) ^ (3 * p) ∂μ) ≤ C) ∧
      ∀ {E : Type*} [NormedAddCommGroup E] (G H : Ω → E),
        AEStronglyMeasurable G μ → AEStronglyMeasurable H μ →
        (∀ᵐ ω ∂μ, max ‖G ω‖ ‖H ω‖ ≤ 1 + ‖Z ω‖) →
        Integrable (fun ω ↦ |‖G ω‖ ^ p - ‖H ω‖ ^ p|) μ ∧
        ENNReal.ofReal (∫ ω, |‖G ω‖ ^ p - ‖H ω‖ ^ p| ∂μ) ≤
          ENNReal.ofReal (C * p) * eLpNorm (fun ω ↦ G ω - H ω) 2 μ := by
  obtain ⟨C, hC, hbin⟩ := exists_integral_one_add_abs_rpow_le (max K 0)
  refine ⟨1 + C, by linarith, ?_⟩
  intro Ω F _ _ μ _ p Z hp hZ hmom
  have hp0 : 0 < p := by linarith
  have hreal (q : ℕ) (hq : 1 ≤ q) (hqp : q ≤ ⌈3 * p⌉₊) :
      Integrable (fun ω => |‖Z ω‖| ^ q) μ ∧
        (∫ ω, |‖Z ω‖| ^ q ∂μ) ^ (1 / (q : ℝ)) ≤ max K 0 * Real.sqrt q / p := by
    have hq0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have hLp : MemLp Z (q : ℝ≥0∞) μ :=
      memLp_iff.mpr ((hmom q hq hqp).trans_lt ENNReal.ofReal_lt_top)
    have hbound := hmom q hq hqp
    have hmono : K * Real.sqrt q / p ≤ max K 0 * Real.sqrt q / p :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) hp0.le
    have hbound' := hbound.trans (ENNReal.ofReal_le_ofReal hmono)
    rw [hLp.eLpNorm_eq_integral_rpow_norm hq0 (by simp), ENNReal.toReal_natCast, ← one_div] at hbound'
    simp_rw [Real.rpow_natCast] at hbound'
    exact ⟨by simpa only [abs_of_nonneg (norm_nonneg _)] using
        hLp.integrable_norm_pow (show q ≠ 0 by omega),
      by simpa only [abs_of_nonneg (norm_nonneg _)] using
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound'⟩
  obtain ⟨hI, hbound⟩ := hbin μ p hp (fun ω => ‖Z ω‖) hreal
  simp only [abs_of_nonneg (norm_nonneg _)] at hI hbound
  refine ⟨⟨hI, hbound.trans (by linarith)⟩, ?_⟩
  intro E _ G H hG hH hmax
  let A (ω : Ω) := 1 + ‖Z ω‖
  let W (ω : Ω) := A ω ^ (p - 1)
  let f (ω : Ω) := ‖G ω‖ ^ p - ‖H ω‖ ^ p
  have hA (ω : Ω) : 1 ≤ A ω := le_add_of_nonneg_right (norm_nonneg _)
  have hA0 (ω : Ω) : 0 ≤ A ω := (by norm_num : (0 : ℝ) ≤ 1).trans (hA ω)
  have hAm : AEStronglyMeasurable A μ := aestronglyMeasurable_const.add hZ.norm
  have hWm : AEStronglyMeasurable W μ :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ p - 1)).comp_aestronglyMeasurable hAm
  have hW0 (ω : Ω) : 0 ≤ W ω := Real.rpow_nonneg (hA0 ω) _
  have hfm : AEStronglyMeasurable f μ :=
    ((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable hG.norm).sub
      ((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable hH.norm)
  have hf : Integrable f μ := by
    apply hI.mono hfm
    filter_upwards [hmax] with ω hω
    have hGω : ‖G ω‖ ^ p ≤ A ω ^ (3 * p) :=
      (Real.rpow_le_rpow (norm_nonneg _) ((le_max_left _ _).trans hω) hp0.le).trans
        (Real.rpow_le_rpow_of_exponent_le (hA ω) (by linarith))
    have hHω : ‖H ω‖ ^ p ≤ A ω ^ (3 * p) :=
      (Real.rpow_le_rpow (norm_nonneg _) ((le_max_right _ _).trans hω) hp0.le).trans
        (Real.rpow_le_rpow_of_exponent_le (hA ω) (by linarith))
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (hA0 ω) _)]
    change |‖G ω‖ ^ p - ‖H ω‖ ^ p| ≤ A ω ^ (3 * p)
    rw [abs_le]
    constructor <;> linarith [Real.rpow_nonneg (norm_nonneg (G ω)) p,
      Real.rpow_nonneg (norm_nonneg (H ω)) p]
  have hWle (ω : Ω) : ‖W ω‖ ^ (2 : ℝ) ≤ A ω ^ (3 * p) := by
    rw [Real.norm_of_nonneg (hW0 ω)]
    dsimp [W]
    rw [← Real.rpow_mul (hA0 ω)]
    exact Real.rpow_le_rpow_of_exponent_le (hA ω) (by linarith)
  have hWI : Integrable (fun ω => ‖W ω‖ ^ (2 : ℝ)) μ :=
    hI.mono_nonneg ((Real.continuous_rpow_const (by norm_num : 0 ≤ (2 : ℝ))).comp_aestronglyMeasurable hWm.norm) (Eventually.of_forall fun _ => by positivity)
      (Eventually.of_forall hWle)
  have hWLp : MemLp W 2 μ := by
    apply (integrable_norm_rpow_iff hWm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)).mp
    simpa using hWI
  have hwint : (∫ ω, ‖W ω‖ ^ (2 : ℝ) ∂μ) ≤ C :=
    (integral_mono hWI hI hWle).trans hbound
  have hwLp : eLpNorm W 2 μ ≤ ENNReal.ofReal (1 + C) := by
    rw [hWLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp), show (2 : ℝ≥0∞).toReal = 2 by simp]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ C ^ (2 : ℝ)⁻¹ := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity)
        hwint (by positivity)
      _ ≤ 1 + C := by
        rw [← one_div, ← Real.sqrt_eq_rpow]
        nlinarith [Real.sq_sqrt hC.le, sq_nonneg (Real.sqrt C - 1)]
  let V (ω : Ω) := p * W ω
  let D (ω : Ω) := G ω - H ω
  have hVm : AEStronglyMeasurable V μ := aestronglyMeasurable_const.mul hWm
  have hDm : AEStronglyMeasurable D μ := hG.sub hH
  have hV : eLpNorm V 2 μ ≤ ENNReal.ofReal (p * (1 + C)) := by
    change eLpNorm (p • W) 2 μ ≤ _
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hp0.le,
      ENNReal.ofReal_mul hp0.le]
    exact mul_le_mul_right hwLp _
  have hdiff : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ V ω * ‖D ω‖ := by
    filter_upwards [hmax] with ω hω
    exact taylor_norm_rpow_sub_le hp (G ω) (H ω) hω
  refine ⟨by simpa only [Real.norm_eq_abs, f] using hf.norm, ?_⟩
  calc
    _ = eLpNorm f 1 μ := by
      rw [eLpNorm_one_eq_lintegral_enorm hfm, ← ofReal_integral_norm_eq_lintegral_enorm hf]
      simp only [f, Real.norm_eq_abs]
    _ ≤ eLpNorm (V • fun ω => ‖D ω‖) 1 μ := eLpNorm_mono_ae_real hfm hdiff
    _ ≤ eLpNorm V 2 μ * eLpNorm (fun ω => ‖D ω‖) 2 μ :=
      eLpNorm_smul_le_mul_eLpNorm hVm hDm.norm
    _ ≤ _ := by
      rw [eLpNorm_norm _ hDm, mul_comm (1 + C) p]
      exact mul_le_mul_left hV _

end AZCondensed.Fresh.RealMoment
