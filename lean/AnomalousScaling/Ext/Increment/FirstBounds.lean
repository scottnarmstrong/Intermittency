module

public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.tau
public import AnomalousScaling.Common.SubGaussian.Basic
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import AnomalousScaling.Common.SubGaussian.Moments
import Algsuperdiff.Assumptions.ShellField.J2Observable
import AnomalousScaling.Frozen.tau_properties
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Proof.Recurrence.Matrix
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Proof.Recurrence.Parameters
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# First-scale bounds for perturbed cell vectors

AZ, Section 14, lines 187–203. The reference profile bounds the mean cell moment and stays bounded
away from zero. The fresh factor is bounded in the moment range of the two-scale comparison.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling

open Proof

/-- Two positive profiles close in the ordinary metric on a half-line have
logarithms close with a uniform constant. -/
theorem inc_log_sub_le {t s : ℝ} (ht : 1 / 2 ≤ t) (hs : 1 / 2 ≤ s) :
    |Real.log t - Real.log s| ≤ 2 * |t - s| := by
  have ht0 : 0 < t := by linarith only [ht]
  have hs0 : 0 < s := by linarith only [hs]
  have h₁ := Real.log_le_sub_one_of_pos (div_pos ht0 hs0)
  rw [Real.log_div ht0.ne' hs0.ne', div_sub_one hs0.ne'] at h₁
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hs0 ht0)
  rw [Real.log_div hs0.ne' ht0.ne', div_sub_one ht0.ne'] at h₂
  have h₁' : (t - s) / s ≤ 2 * |t - s| := by
    rw [div_le_iff₀ hs0]
    nlinarith only [le_abs_self (t - s), mul_nonneg (abs_nonneg (t - s))
      (show 0 ≤ 2 * s - 1 by linarith only [hs])]
  have h₂' : (s - t) / t ≤ 2 * |t - s| := by
    rw [div_le_iff₀ ht0]
    nlinarith only [neg_le_abs (t - s), mul_nonneg (abs_nonneg (t - s))
      (show 0 ≤ 2 * t - 1 by linarith only [ht])]
  exact abs_le.2 ⟨by linarith only [h₂.trans h₂'], h₁.trans h₁'⟩

/-- Uniform upper and lower bounds from the first-scale log law, for any of
the positive finite arguments of that law. -/
theorem inc_profile_bounds {d : ℕ} (hd : 2 ≤ d) {cstar γ p : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hγ : 0 < γ ∧ γ ≤ 1 / 256)
    (hp : 2 ≤ p) {g J₀ : ℕ} (hg : p ^ 2 * γ * g ≤ J₀)
    {ν s s₀ ε : ℝ} (hν : 0 < ν) (hs : 0 < s) (hs₀ : 0 < s₀)
    (hbase : |Real.log s₀| ≤ ε) (l : ℤ)
    (hl : |Real.log (s / s₀) - growthExponent d p * tau ν γ cstar l g| ≤ ε) :
    1 - 2 * ε ≤ s ∧ s ≤ Real.exp (Real.log 3 * J₀ + 2 * ε) := by
  have hτ0 : 0 ≤ tau ν γ cstar l g := recurrence_tau_nonneg _ _ _ hγ.1 hcstar.1 l g
  have hτ := ((tau_properties cstar hcstar γ hγ ν hν).2.1 l g).2
  have hA0 : 0 ≤ growthExponent d p := by
    unfold growthExponent
    positivity
  have hA : growthExponent d p ≤ p ^ 2 := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact (AnomalousScaling.Range.growth_exponent_bounds hp hd').2.1.trans
      (div_le_self (sq_nonneg p) (by norm_num))
  have hlo : -(2 * ε) ≤ Real.log s := by
    rw [Real.log_div hs.ne' hs₀.ne'] at hl
    linarith only [(abs_le.1 hbase).1, (abs_le.1 hl).1, mul_nonneg hA0 hτ0]
  have hhi : Real.log s ≤ Real.log 3 * J₀ + 2 * ε := by
    rw [Real.log_div hs.ne' hs₀.ne'] at hl
    have hx : growthExponent d p * tau ν γ cstar l g ≤ Real.log 3 * J₀ := calc
      _ ≤ p ^ 2 * tau ν γ cstar l g := mul_le_mul_of_nonneg_right hA hτ0
      _ ≤ p ^ 2 * (Real.log 3 * γ * g) := mul_le_mul_of_nonneg_left hτ (sq_nonneg _)
      _ = Real.log 3 * (p ^ 2 * γ * g) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (Real.log_nonneg (by norm_num))
    linarith only [(abs_le.1 hbase).2, (abs_le.1 hl).2, hx]
  rw [← Real.exp_log hs]
  have hlow : 1 - 2 * ε ≤ Real.exp (-(2 * ε)) := by
    linarith only [Real.add_one_le_exp (-(2 * ε))]
  exact ⟨hlow.trans (Real.exp_le_exp.mpr hlo),
    Real.exp_le_exp.mpr hhi⟩

/-- The subgaussian bound controls the moments of the fresh matrix uniformly
when the product of the moment order and the standard deviation is bounded. -/
theorem inc_fresh_op_moment {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Mat d} {b q : ℝ}
    (hT : AEMeasurable T μ) (hq : 1 ≤ q) (hb : 0 ≤ b)
    (hψ : SubGaussian.psi2Norm (fun ω ↦ matrixOperatorNorm (T ω)) μ ≤ ENNReal.ofReal b) :
    eLpNorm (fun ω ↦ matrixOperatorNorm (1 + T ω)) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (1 + 2 * Real.sqrt q * b) := by
  have hTm : AEStronglyMeasurable (fun ω ↦ matrixOperatorNorm (T ω)) μ :=
    ((ShellField.continuous_matrixOperatorNorm (d := d)).measurable.comp_aemeasurable hT).aestronglyMeasurable
  have h1T : AEMeasurable (fun ω ↦ 1 + T ω) μ :=
    AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦
      ((Matrix.measurable_apply (i := i) (j := j)).comp_aemeasurable hT).const_add _
  have hm : AEStronglyMeasurable (fun ω ↦ matrixOperatorNorm (1 + T ω)) μ :=
    (ShellField.continuous_matrixOperatorNorm.measurable.comp_aemeasurable h1T).aestronglyMeasurable
  have hx : eLpNorm (fun ω ↦ matrixOperatorNorm (T ω)) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (2 * Real.sqrt q * b) := by
    have hq0 : 0 < q := zero_lt_one.trans_le hq
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top hTm,
      ENNReal.toReal_ofReal hq0.le, ENNReal.ofReal_mul (by positivity)]
    exact (SubGaussian.eLpNorm'_le_psi2Norm hq).trans (mul_le_mul_right hψ _)
  have hh (ω) : ‖matrixOperatorNorm (1 + T ω)‖ ≤ 1 + matrixOperatorNorm (T ω) := by
    rw [Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)]
    have h := matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub
      (1 + T ω) (1 : Mat d)
    rwa [matrixOperatorNorm_one, add_sub_cancel_left] at h
  refine (eLpNorm_mono_real (g := fun ω ↦ 1 + matrixOperatorNorm (T ω)) hm hh).trans
    ((eLpNorm_add_le (ENNReal.one_le_ofReal.2 hq)).trans ?_)
  rw [eLpNorm_const _ (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hq)).ne' (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow, mul_one, Real.enorm_of_nonneg zero_le_one,
    ENNReal.ofReal_add zero_le_one (by positivity)]
  exact add_le_add_right hx _

end AnomalousScaling
