module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.OuterColumn
public import AnomalousScaling.Root.Moments.Centre
public import AnomalousScaling.Frozen.Defs.sigmaBar
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.BlockFields
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.LocalStability.Defs.Field
import AnomalousScaling.LocalStability.Est.Shell
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Count.ShellColumns
import AnomalousScaling.Prelim.Shared.CubePerturb
import AnomalousScaling.TwoLevel.Defs.ShellBand

/-! # The centred error of a cell

Step 5e of Section 11 (`sections/12-order.tex:225`): `a_m - (k_m - k_n)_Q = a_n + K - (K)_Q` with
`K = k_m - k_n`, and the perturbation estimate bounds the error factor of the cell by the error
of `a_n` and the column of the shells above the cell.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.TwoLevel
open scoped ENNReal

namespace QuenchedIntermittency.OrderBlock

variable {d : ℕ}

/-- `‖k_m - k_n‖_{(n)} ≤ 6 c b`. -/
private theorem skewSize_band_le {γ σ c : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hc : 0 ≤ c) {n m : ℤ}
    (hnm : n ≤ m) (hnσ : σ⁻¹ * (3 : ℝ) ^ (γ * n) ≤ c * Real.sqrt γ) (ω : ℤ → ShellField d)
    (hω : Cutoff.LowerTailGood ω) (z : Vec d) (htop : outerColumn γ ω z n ≠ ∞) :
    IsSkewW2Infty (cube z n) (shellBand ω n m) ∧
      skewSize σ n (cube z n) (shellBand ω n m) ≤
        ENNReal.ofReal (6 * c * (outerColumn γ ω z n).toReal) := by
  have hband : shellBand ω n m = fun y ↦ ∑ k ∈ Finset.Ioc n m, ω k y := by
    funext y
    rcases shellBand_eq_sum ω hnm with ⟨-, h⟩ | h
    · exact h y
    · have := LocalStability.coeffField_sub_coeffField (ν := 0) (x := y) hω hnm
      rw [coeffField_eq_add_shellBand 0 ω n m y, add_sub_cancel_left] at this
      exact this
  have hU := compare_cube_domain z n
  have hder := LocalStability.locEst_isSkewW2Infty_sum ω (Finset.Ioc n m) hU.1.2.2
    (cube_isDomain z n).2.1
  rw [hband]
  refine ⟨hder.1, ?_⟩
  have hfin (k : ℤ) : countZeta γ ∅ ω z n k ≠ ∞ := (countZeta_lt_top γ ∅ ω z n k).ne
  have h₁ := outerShells_sum_le hγ hσ hc hnσ ω z 0 (by simp) m (l := n) (by simp) hfin htop
  let o := (outerColumn γ ω z n).toReal
  have ho : 0 ≤ o := ENNReal.toReal_nonneg
  have h₂ : ∑ k ∈ Finset.Ioc n m, (3 : ℝ) ^ (γ * k - 2 * k) * (countZeta γ ∅ ω z n k).toReal ≤
      σ * (3 * c * o) * (3 : ℝ) ^ (-(2 * n)) := by
    have hz : (0 : ℝ) ≤ 3 ^ (-n) := (zpow_pos three_pos _).le
    have e : (3 : ℝ) ^ (-(2 * n)) = 3 ^ (-n) * 3 ^ (-n) := by
      rw [← zpow_add₀ three_ne_zero]
      congr 1
      ring
    rw [e, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ hz)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk' : (n : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ioc.1 hk).1.le
    rw [mul_right_comm, ← Real.rpow_intCast, ← Real.rpow_add three_pos]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      ENNReal.toReal_nonneg
    push_cast
    linarith only [hk']
  have hs₁ := essSup_le_of_ae_le (μ := volume.restrict (cube z n))
    (f := fun y ↦ ENNReal.ofReal (Algsuperdiff.Frozen.Section24.matrixDerivativeNorm
      (fderiv ℝ (fun y ↦ ∑ k ∈ Finset.Ioc n m, ω k y) y)))
    (ENNReal.ofReal (σ * (3 * c * o) * (3 : ℝ) ^ (-n)))
    ((ae_restrict_mem hU.1.isOpen.measurableSet).mono fun y hy ↦ ENNReal.ofReal_le_ofReal
      (((hder.2 y).1.trans (shells_deriv_le hfin _ hy).2.1).trans h₁))
  have hs₂ := essSup_le_of_ae_le (μ := volume.restrict (cube z n))
    (f := fun y ↦ ENNReal.ofReal (Algsuperdiff.Frozen.Section24.matrixSecondDerivativeNorm
      (fderiv ℝ (fderiv ℝ (fun y ↦ ∑ k ∈ Finset.Ioc n m, ω k y)) y)))
    (ENNReal.ofReal (σ * (3 * c * o) * (3 : ℝ) ^ (-(2 * n))))
    ((ae_restrict_mem hU.1.isOpen.measurableSet).mono fun y hy ↦ ENNReal.ofReal_le_ofReal
      (((hder.2 y).2.trans (shells_deriv_le hfin _ hy).2.2).trans h₂))
  have hz (e : ℤ) : (0 : ℝ) < 3 ^ e := zpow_pos three_pos e
  have hB : 0 ≤ σ * (3 * c * o) := by positivity
  unfold skewSize
  refine (mul_le_mul_right (add_le_add (mul_le_mul_right hs₁ _) (mul_le_mul_right hs₂ _)) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (hz _).le, ← ENNReal.ofReal_mul (hz _).le,
    ← ENNReal.ofReal_add (mul_nonneg (hz _).le (mul_nonneg hB (hz _).le))
      (mul_nonneg (hz _).le (mul_nonneg hB (hz _).le)), ← ENNReal.ofReal_mul (inv_pos.2 hσ).le]
  congr 1
  have e (p : ℤ) : (3 : ℝ) ^ p * (σ * (3 * c * o) * 3 ^ (-p)) = σ * (3 * c * o) := by
    rw [mul_left_comm, ← zpow_add₀ three_ne_zero, add_neg_cancel, zpow_zero, mul_one]
  rw [e, e, ← mul_add, inv_mul_cancel_left₀ hσ.ne']
  ring

/-- The error factor of the cell `z + □_n` for the centred field `a_m` is at most
`C (1 + E + b)³`, with the error `E` of `a_n` and the column `b` of the shells above `n`. -/
theorem exists_cellError_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {c : ℝ} (hc : 0 ≤ c) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
      ∀ (z : Vec d) (n m : ℤ), n ≤ m →
      (sigmaBar M n)⁻¹ * (3 : ℝ) ^ (M.gamma * n) ≤ c * Real.sqrt M.gamma →
      outerColumn M.gamma ω z n ≠ ∞ →
      1 + homogErrorS (1 / 32) 1 z n
          (fun p ↦ coeffField M.nu m ω p - rootCutoffShift M.nu 1 z n m ω) (sigmaBar M n) ≤
        C * (1 + homogErrorS (1 / 32) 1 z n (coeffField M.nu n ω).toFun (sigmaBar M n) +
          (outerColumn M.gamma ω z n).toReal) ^ 3 := by
  obtain ⟨C₀, hC₀, h⟩ := AnomalousScaling.LocalStability.exists_homogErrorS_add_smooth_skew_le d hd
  refine ⟨(1 + 32 * C₀) * (1 + 6 * c) ^ 3, ?_, fun M ω hω z n m hnm hσ htop ↦ ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (by linarith only [hC₀])
      (one_le_pow₀ (by linarith only [hc]))
  have hσ₀ : 0 < sigmaBar M n := (Annealed.sigmaBar M n).2
  obtain ⟨hskew, hsize⟩ := skewSize_band_le M.shellPrefix.gamma_pos hσ₀ hc hnm hσ ω hω z htop
  let o := (outerColumn M.gamma ω z n).toReal
  have ho : 0 ≤ o := ENNReal.toReal_nonneg
  let E := homogErrorS (1 / 32) 1 z n (coeffField M.nu n ω).toFun (sigmaBar M n)
  have hE : 0 ≤ E := homogErrorS_nonneg (by norm_num) ..
  let B := (skewSize (sigmaBar M n) n (cube z n) (shellBand ω n m)).toReal
  have hB₀ : 0 ≤ B := ENNReal.toReal_nonneg
  have hB : B ≤ 6 * c * o := ENNReal.toReal_le_of_le_ofReal (by positivity) hsize
  have hfield (p : Vec d) : coeffField M.nu m ω p - rootCutoffShift M.nu 1 z n m ω =
      coeffField M.nu n ω p +
        (shellBand ω n m p - volumeAverageMat (cube z n) (shellBand ω n m)) := by
    have e : (fun p ↦ coeffField M.nu m ω p - coeffField M.nu n ω p) = shellBand ω n m := by
      funext p
      rw [coeffField_eq_add_shellBand M.nu ω n m p, add_sub_cancel_left]
    rw [rootCutoffShift, ite_eq_left hnm, compare_rotCube_one, e,
      coeffField_eq_add_shellBand M.nu ω n m p]
    abel
  simp only [hfield]
  have hell := rootAdjusted_elliptic M.nu_pos (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) z n m ω
  simp only [compare_rotCube_one, hfield] at hell
  have hmain := h z n (1 / 32) (sigmaBar M n) (by norm_num) le_rfl hσ₀ (coeffField M.nu n ω).toFun
    (shellBand ω n m) (coeffField_isUniformlyElliptic M.nu_pos n ω (cube_isDomain z n).2.1)
    hskew hell
  change _ ≤ C₀ * (1 / 32)⁻¹ * (1 + E + B) ^ 2 * (E + B) at hmain
  have hX : 1 ≤ 1 + E + B := by linarith only [hE, hB₀]
  have hX₀ := zero_le_one.trans hX
  have h₁ : (1 + E + B) ^ 2 * (E + B) ≤ (1 + E + B) ^ 3 := by
    rw [pow_succ _ 2]
    exact mul_le_mul_of_nonneg_left (by linarith only) (by positivity)
  have h₂ : 1 + E + B ≤ (1 + 6 * c) * (1 + E + o) := by
    have : 0 ≤ 6 * c * (1 + E) + o := by positivity
    linarith only [this, hB]
  have h₃ := pow_le_pow_left₀ hX₀ h₂ 3
  rw [mul_pow] at h₃
  have h₄ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 32 * C₀ by positivity)
  have h₅ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 1 + 32 * C₀ by positivity)
  have h₆ : (1 : ℝ) ≤ (1 + E + B) ^ 3 := one_le_pow₀ hX
  rw [mul_assoc]
  refine le_trans ?_ h₅
  norm_num at hmain
  linarith only [hmain, h₄, h₆]

end QuenchedIntermittency.OrderBlock
