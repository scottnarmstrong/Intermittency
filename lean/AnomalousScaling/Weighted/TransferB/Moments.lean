module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Norm bounds used in the transfer of canonical errors

AZ `sections/08-weighted.tex:447-451`: the norm of an affine function of two variables, the norm
of `exp (λ Z²)` for a variable with a Gaussian moment, and Hölder's inequality with the two
exponents `2m`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Weighted

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- `‖a + P (r + Z + S)‖_q ≤ a + P (r + z + w)`. -/
theorem transferB_eLpNorm_affine {Z S : Ω → ℝ} {a P r z w : ℝ} (ha : 0 ≤ a) (hP : 0 ≤ P)
    (hr : 0 ≤ r) (hz : 0 ≤ z) (hw : 0 ≤ w) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hZ : eLpNorm Z q μ ≤ ENNReal.ofReal z)
    (hS : eLpNorm S q μ ≤ ENNReal.ofReal w) :
    eLpNorm (fun ω ↦ a + P * (r + Z ω + S ω)) q μ ≤ ENNReal.ofReal (a + P * (r + z + w)) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hconst : ∀ c : ℝ, 0 ≤ c → eLpNorm (fun _ : Ω ↦ c) q μ ≤ ENNReal.ofReal c := fun c hc ↦ by
    refine (eLpNorm_le_of_ae_bound (C := c) aestronglyMeasurable_const
      (Filter.Eventually.of_forall fun _ ↦ (Real.norm_of_nonneg hc).le)).trans_eq ?_
    rw [measure_univ, ENNReal.one_rpow, one_mul]
  have heq : (fun ω ↦ a + P * (r + Z ω + S ω)) =
      (fun _ ↦ a) + P • ((fun _ ↦ r) + Z + S) := by
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : eLpNorm ((fun _ ↦ r) + Z + S) q μ ≤ ENNReal.ofReal (r + z + w) := by
    rw [ENNReal.ofReal_add (add_nonneg hr hz) hw, ENNReal.ofReal_add hr hz]
    refine (eLpNorm_add_le hq).trans (add_le_add ?_ hS)
    exact (eLpNorm_add_le hq).trans (add_le_add (hconst r hr) hZ)
  have hnn : 0 ≤ P * (r + z + w) := mul_nonneg hP (add_nonneg (add_nonneg hr hz) hw)
  rw [heq, ENNReal.ofReal_add ha hnn]
  refine (eLpNorm_add_le hq).trans (add_le_add (hconst a ha) ?_)
  rw [ENNReal.ofReal_mul hP, ← Real.enorm_of_nonneg hP]
  exact eLpNorm_const_smul_le.trans (mul_le_mul_right hsum _)

omit [IsProbabilityMeasure μ] in
/-- If `E exp (c Z²) ≤ 2` and `λ q ≤ c` then `‖exp (λ Z²)‖_q ≤ 2`. -/
theorem transferB_eLpNorm_exp_sq_le {Z : Ω → ℝ} (hZm : AEStronglyMeasurable Z μ) {c lam q : ℝ}
    (hq : 1 ≤ q) (hlq : lam * q ≤ c)
    (hint : ∫⁻ ω, ENNReal.ofReal (Real.exp (c * Z ω ^ 2)) ∂μ ≤ 2) :
    eLpNorm (fun ω ↦ Real.exp (lam * Z ω ^ 2)) (ENNReal.ofReal q) μ ≤ 2 := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hm : AEStronglyMeasurable (fun ω ↦ Real.exp (lam * Z ω ^ 2)) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable ((hZm.pow 2).const_mul lam)
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hq0.le, eLpNorm'_eq_lintegral_enorm]
  have h1 : ∫⁻ ω, ‖Real.exp (lam * Z ω ^ 2)‖ₑ ^ q ∂μ ≤ 2 := by
    refine le_trans (lintegral_mono fun ω ↦ ?_) hint
    rw [Real.enorm_of_nonneg (Real.exp_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hq0.le, ← Real.exp_mul]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hlq (sq_nonneg _)
  refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans ?_
  refine (ENNReal.rpow_le_rpow_of_exponent_le one_le_two ?_).trans_eq (ENNReal.rpow_one 2)
  rw [div_le_one hq0]
  exact hq

omit [IsProbabilityMeasure μ] in
/-- Hölder's inequality `‖f g‖_m ≤ ‖f‖_{2m} ‖g‖_{2m}`. -/
theorem transferB_eLpNorm_mul_le {f g : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) {m : ℝ} :
    eLpNorm (fun ω ↦ f ω * g ω) (ENNReal.ofReal m) μ ≤
      eLpNorm f (ENNReal.ofReal (2 * m)) μ * eLpNorm g (ENNReal.ofReal (2 * m)) μ := by
  have : ENNReal.HolderTriple (ENNReal.ofReal (2 * m)) (ENNReal.ofReal (2 * m))
      (ENNReal.ofReal m) := ⟨by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← two_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
  have h := eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal (2 * m))
    (q := ENNReal.ofReal (2 * m)) (r := ENNReal.ofReal m) hf hg
  exact h

end AnomalousScaling.Weighted
