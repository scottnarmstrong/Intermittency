module

public import QuenchedIntermittency.Ext.UpdB.OrderActive.Shell
import AnomalousScaling.Common.SubGaussian.Hoeffding
import AnomalousScaling.Fresh.Shell.Average

/-! # Concentration of the active block

Coordinatewise Hoeffding bounds the matrix sum by the square root of
the sum of squared shell amplitudes.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Fresh AnomalousScaling.SubGaussian
open scoped ENNReal

namespace QuenchedIntermittency.OrderActive

variable {d : ℕ} [NeZero d]

/-- The sub-Gaussian scale of a weighted block is bounded by the quadratic
sum of the scales of its independent shell contributions. -/
theorem exists_activeMatrix_psi2Norm_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (I : Finset ℤ) (a : ℤ → ℝ) (x : Vec d),
        psi2Norm (fun ω : ℤ → ShellField d ↦
          matrixOperatorNorm (∑ k ∈ I, a k • oneShellStationary x (ω k))) M.P.toMeasure ≤
          ENNReal.ofReal (C * Real.sqrt (∑ k ∈ I, (a k * (3 : ℝ) ^ (γ * (k : ℝ))) ^ 2)) := by
  obtain ⟨B, hB, hsh⟩ := exists_stationaryShell_psi2Norm_le d
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  refine ⟨(d : ℝ) ^ 2 * (7 * B), by positivity, fun M γ cstar hM I a x ↦ ?_⟩
  let μ := M.P.toMeasure
  let S (k : ℤ) (ω : ℤ → ShellField d) := oneShellStationary x (ω k)
  let A (ω : ℤ → ShellField d) := ∑ k ∈ I, a k • S k ω
  let b := Real.sqrt (∑ k ∈ I, (a k * (3 : ℝ) ^ (γ * (k : ℝ))) ^ 2)
  have hcoord (i j : Fin d) : Measurable (fun ω ↦ A ω i j) := by
    simp only [A, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.measurable_fun_sum I fun k _ ↦
      ((measurable_oneShellStationary_apply x i j).comp (measurable_pi_apply k)).const_mul _
  rw [mul_assoc]
  refine psi2Norm_matrixOperatorNorm_le hcoord ?_
  intro i j
  let X (k : ℤ) (ω : ℤ → ShellField d) := a k * S k ω i j
  let Y (k : ℤ) (z : ShellField d) := a k * oneShellStationary x z i j
  have hY (k : ℤ) : Measurable (Y k) := (measurable_oneShellStationary_apply x i j).const_mul _
  have hX (k : ℤ) : Measurable (X k) := (hY k).comp (measurable_pi_apply k)
  have hind : iIndepFun X μ := M.shellPrefix.independent.comp Y hY
  have hcenter (k : ℤ) : ∫ ω, X k ω ∂μ = 0 := by
    let f : Mat d → ℝ := fun T ↦ a k * T i j
    have hf : Measurable f := ((measurable_pi_apply j).comp
      (measurable_pi_apply i : Measurable (fun A : Mat d ↦ A i))).const_mul _
    have h := ((stationaryShell_identDistrib_neg M γ cstar hM x k).comp hf).integral_eq
    change (∫ ω, X k ω ∂μ) = ∫ ω, a k * (-S k ω) i j ∂μ at h
    simp only [Matrix.neg_apply, mul_neg, integral_neg] at h
    linarith only [h]
  have hscale (k : ℤ) : psi2Norm (X k) μ ≤
      ENNReal.ofReal (B * (|a k| * (3 : ℝ) ^ (γ * (k : ℝ)))) := by
    have hnorm : psi2Norm (fun ω ↦ S k ω i j) μ ≤
        ENNReal.ofReal (B * (3 : ℝ) ^ (γ * (k : ℝ))) := by
      refine (psi2Norm_mono_ae (.of_forall fun ω ↦ ?_)).trans (hsh M γ cstar hM k x)
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)]
      exact abs_entry_le_matrixOperatorNorm _ i j
    change psi2Norm (fun ω ↦ a k • S k ω i j) μ ≤ _
    rw [psi2Norm_const_smul]
    refine (mul_le_mul_right hnorm _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    ring
  have hs := psi2Norm_sum_sq_le_of_iIndepFun hind I (fun k _ ↦ (hX k).aemeasurable)
    (fun k _ ↦ hcenter k)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hsum : ∑ k ∈ I, psi2Norm (X k) μ ^ 2 ≤ ENNReal.ofReal (B ^ 2 * b ^ 2) := by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg (a k * (3 : ℝ) ^ (γ * (k : ℝ)))),
      Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hnn : 0 ≤ B * (|a k| * (3 : ℝ) ^ (γ * (k : ℝ))) := by positivity
    rw [show B ^ 2 * (a k * (3 : ℝ) ^ (γ * (k : ℝ))) ^ 2 =
        (B * (|a k| * (3 : ℝ) ^ (γ * (k : ℝ)))) ^ 2 by simp only [mul_pow, sq_abs],
      ENNReal.ofReal_pow hnn]
    exact pow_le_pow_left' (hscale k) 2
  have heq : (fun ω ↦ A ω i j) = fun ω ↦ ∑ k ∈ I, X k ω := by
    funext ω
    simp only [A, X, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (hs.trans
    ((mul_le_mul_right hsum 48).trans ?_))
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat 48,
    ← ENNReal.ofReal_mul (by norm_num)]
  change ENNReal.ofReal (48 * (B ^ 2 * b ^ 2)) ≤ ENNReal.ofReal ((7 * B * b) ^ 2)
  exact ENNReal.ofReal_le_ofReal (by nlinarith only [sq_nonneg (B * b)])

end QuenchedIntermittency.OrderActive
