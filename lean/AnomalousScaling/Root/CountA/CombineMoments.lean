module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Combining the three contributions to the outside count

The last step of `sections/07-root.tex:419`, using Hölder twice.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Root

private theorem countA_exp_norm_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) {a q : ℝ} (hq : 1 ≤ q)
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (a * q * X ω)) ∂μ ≤ ENNReal.ofReal (5 / 4)) :
    eLpNorm (fun ω ↦ Real.exp (a * X ω)) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (5 / 4) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (a * X ω)) μ :=
    (hX.const_mul a).exp.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal ((ENNReal.ofReal_pos.2 hq0).ne')
    ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hq0.le]
  have he (ω : Ω) : ‖Real.exp (a * X ω)‖ₑ ^ q = ENNReal.ofReal (Real.exp (a * q * X ω)) := by
    rw [Real.enorm_of_nonneg (Real.exp_nonneg _), ENNReal.ofReal_rpow_of_nonneg
      (Real.exp_nonneg _) hq0.le, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 2
    ring
  simp only [he]
  refine (ENNReal.rpow_le_rpow h (by positivity)).trans ?_
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (5 / 4) := ENNReal.one_le_ofReal.2 (by norm_num)
  rw [one_div]
  exact (ENNReal.rpow_le_rpow_of_exponent_le h1
    ((inv_le_one₀ hq0).2 hq)).trans_eq (ENNReal.rpow_one _)

/-- Moments of the three contributions at four times the requested order
give the bound for the exponential of their sum plus one. -/
theorem countA_norm_exp_outside_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a q : ℝ} (hq : 1 ≤ q)
    {X Y Z : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (h₁ : ∫⁻ ω, ENNReal.ofReal (Real.exp ((a * (4 * q)) * X ω)) ∂μ ≤ ENNReal.ofReal (5 / 4))
    (h₂ : ∫⁻ ω, ENNReal.ofReal (Real.exp ((a * (4 * q)) * Y ω)) ∂μ ≤ ENNReal.ofReal (5 / 4))
    (h₃ : ∫⁻ ω, ENNReal.ofReal (Real.exp ((a * (4 * q)) * Z ω)) ∂μ ≤ ENNReal.ofReal (5 / 4)) :
    eLpNorm (fun ω ↦ Real.exp (a * (1 + X ω + Y ω + Z ω))) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (2 * Real.exp a) := by
  let f (ω : Ω) := Real.exp (a * X ω)
  let g (ω : Ω) := Real.exp (a * Y ω)
  let j (ω : Ω) := Real.exp (a * Z ω)
  let p := ENNReal.ofReal q
  let r := ENNReal.ofReal (2 * q)
  let s := ENNReal.ofReal (4 * q)
  let B : ℝ≥0∞ := ENNReal.ofReal (5 / 4)
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hf : Measurable f := (hX.const_mul a).exp
  have hg : Measurable g := (hY.const_mul a).exp
  have hj : Measurable j := (hZ.const_mul a).exp
  have hQ : 1 ≤ 4 * q := by linarith only [hq]
  have hf₀ : eLpNorm f s μ ≤ B := countA_exp_norm_le hX hQ h₁
  have hg₀ : eLpNorm g s μ ≤ B := countA_exp_norm_le hY hQ h₂
  have hj₀ : eLpNorm j s μ ≤ B := countA_exp_norm_le hZ hQ h₃
  have hr : r = 2 * p := by
    simp only [p, r, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  have hs : s = 2 * r := by
    dsimp only [s, r]
    rw [show 4 * q = 2 * (2 * q) by ring]
    simp only [ ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  have hhold (u v : Ω → ℝ) (hu : Measurable u) (hv : Measurable v) (t : ℝ≥0∞) :
      eLpNorm (u * v) t μ ≤ eLpNorm u (2 * t) μ * eLpNorm v (2 * t) μ := by
    let : ENNReal.HolderTriple (2 * t) (2 * t) t := ⟨by
      rw [← two_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)), ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num)
        (by simp : (2 : ℝ≥0∞) ≠ ∞), one_mul]⟩
    exact eLpNorm_smul_le_mul_eLpNorm hu.aestronglyMeasurable hv.aestronglyMeasurable
  have hfr : eLpNorm f r μ ≤ B :=
    (eLpNorm_le_eLpNorm_of_exponent_le
      (ENNReal.ofReal_le_ofReal (show 2 * q ≤ 4 * q by linarith only [hq0]))).trans hf₀
  have hprod : eLpNorm (f * (g * j)) p μ ≤ B ^ 3 := by
    refine (hhold f (g * j) hf (hg.mul hj) p).trans ?_
    rw [← hr, pow_succ, pow_two]
    have hgj := hhold g j hg hj r
    rw [← hs] at hgj
    rw [mul_comm (B * B) B]
    exact mul_le_mul' hfr (hgj.trans (mul_le_mul' hg₀ hj₀))
  have he : (fun ω ↦ Real.exp (a * (1 + X ω + Y ω + Z ω))) =
      Real.exp a • (f * (g * j)) := by
    funext ω
    change _ = Real.exp a * (f ω * (g ω * j ω))
    dsimp only [f, g, j]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [he, eLpNorm_const_smul, Real.enorm_of_nonneg (Real.exp_nonneg _)]
  refine (mul_le_mul_right hprod _).trans ?_
  rw [show B ^ 3 = ENNReal.ofReal ((5 / 4 : ℝ) ^ 3) by
    exact (ENNReal.ofReal_pow (by norm_num) _).symm,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm 2]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by norm_num) (Real.exp_nonneg _))

end AnomalousScaling.Root
