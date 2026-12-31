module

public import LagrangianIntermittency.Ext.Floor.BadScales.Defs
import AnomalousScaling.Common.SubGaussian.Lemma

/-! # The single-shell estimates for the floor charge

The normalized charge uses the translated derivative sum in the ABK26 shell
tail, with the scale factor (3^{-(1-\gamma)(j-i)}). -/

public section

open Homogenization MeasureTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.Stream
open scoped ENNReal

noncomputable section

namespace LagrangianIntermittency

variable {d : ℕ}

/-- Derivative gauges give a nonnegative charge on every shell sequence. -/
theorem floorCharge_nonneg (M : ABKModel d) (i j : ℤ) (hij : i ≤ j) (z : Vec d)
    (ω : ℤ → ShellField d) : 0 ≤ floorCharge M i j hij z ω := by
  refine mul_nonneg (Real.rpow_nonneg (by norm_num) _) (add_nonneg ?_ (mul_nonneg ?_ ?_))
  · exact localCubeSecondDerivNorm_nonneg _ _
  · positivity
  · exact localCubeDerivNorm_nonneg _ _

/-- The fluctuation at a fixed shell and cube is a measurable function of that shell. -/
theorem floorCharge_measurable_shell (M : ABKModel d) (i j : ℤ) (hij : i ≤ j) (z : Vec d) :
    Measurable (fun s : ShellField d ↦
      floorCharge M i j hij z (fun _ ↦ s)) := by
  exact Measurable.const_mul
    (((measurable_localCubeSecondDerivNorm i).comp (ShellField.measurable_translate z)).add
      (((measurable_localCubeDerivNorm i).comp (ShellField.measurable_translate z)).const_mul _)) _

/-- AZ's Gaussian tail on the translated test cube, with the charge normalization of (9.6). -/
theorem floorCharge_gaussian_tail (M : ABKModel d) (i j : ℤ) (hij : i ≤ j) (z : Vec d)
    (t : ℝ) (ht : 1 ≤ t) :
    M.P.toMeasure {ω | (3 : ℝ) ^ ((M.gamma - 1) * ((j : ℝ) - (i : ℝ))) * t <
      floorCharge M i j hij z ω} ≤ ENNReal.ofReal (Real.exp (-(t ^ 2))) := by
  have hscale : 0 < (3 : ℝ) ^ ((1 - M.gamma) * (i : ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have htail := IndependentSums.IsBigOWith.const_mul hscale.le
    (isBigOWith_gammaSigma_shellDerivGauge_cube_translate M hij z)
  rw [IndependentSums.isBigOWith_gammaSigma_iff] at htail
  have hamp : (3 : ℝ) ^ ((1 - M.gamma) * (i : ℝ)) * Real.rpow 3 ((M.gamma - 1) * (j : ℝ)) =
      (3 : ℝ) ^ ((M.gamma - 1) * ((j : ℝ) - (i : ℝ))) := by
    change (3 : ℝ) ^ ((1 - M.gamma) * (i : ℝ)) * (3 : ℝ) ^ ((M.gamma - 1) * (j : ℝ)) = _
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have hcharge (ω : ℤ → ShellField d) :
      floorCharge M i j hij z ω = (3 : ℝ) ^ ((1 - M.gamma) * (i : ℝ)) *
        (localCubeDerivNorm i (ShellField.translate z (ω j)) +
          (3 : ℝ) ^ i * localCubeSecondDerivNorm i (ShellField.translate z (ω j))) := by
    have hfirst : (3 : ℝ) ^ ((2 - M.gamma) * (i : ℝ)) * (3 : ℝ) ^ (-i) =
        (3 : ℝ) ^ ((1 - M.gamma) * (i : ℝ)) := by
      rw [← Real.rpow_intCast, ← Real.rpow_add (by norm_num), Int.cast_neg]
      congr 1
      ring
    have hsecond : (3 : ℝ) ^ ((1 - M.gamma) * (i : ℝ)) * (3 : ℝ) ^ i =
        (3 : ℝ) ^ ((2 - M.gamma) * (i : ℝ)) := by
      rw [← Real.rpow_intCast, ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    rw [floorCharge, mul_add, mul_add, mul_left_comm _ ((3 : ℝ) ^ i), ← mul_assoc,
      ← mul_assoc, hfirst]
    rw [mul_comm ((3 : ℝ) ^ i), hsecond, add_comm]
  have hbound := htail ht
  rw [hamp, IndependentSums.upperTailEvent] at hbound
  simp_rw [← hcharge] at hbound
  rw [← Real.rpow_natCast]
  norm_num only [Nat.cast_ofNat]
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).2 hbound

/-- A square-exponential moment for the long-shell charge, with a universal
constant sufficient for the bad-scale estimate. -/
theorem floorCharge_diagonal_exp_sq (M : ABKModel d) (j : ℤ) (z : Vec d) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (floorCharge M j j le_rfl z ω ^ 2 / 4))
      ∂M.P.toMeasure) ≤ 2 := by
  let X : (ℤ → ShellField d) → ℝ := floorCharge M j j le_rfl z
  have hm : Measurable X :=
    (floorCharge_measurable_shell M j j le_rfl z).comp (measurable_pi_apply j)
  have hn (ω : ℤ → ShellField d) : ‖X ω‖ = X ω :=
    Real.norm_of_nonneg (floorCharge_nonneg M j j le_rfl z ω)
  have hp := AnomalousScaling.SubGaussian.psi2Norm_le_two_of_gaussian_tail
    hm.aestronglyMeasurable (fun t ht ↦ by
      simp only [hn]
      simpa only [sub_self, mul_zero, Real.rpow_zero, one_mul] using
        floorCharge_gaussian_tail M j j le_rfl z t ht)
  simpa only [hn, X, show (2 : ℝ) ^ 2 = 4 by norm_num] using
    AnomalousScaling.SubGaussian.lintegral_exp_sq_le_two_of_le hm.aestronglyMeasurable
      (by norm_num : (0 : ℝ) < 2) (by simpa only [ENNReal.ofReal_ofNat] using hp)

end LagrangianIntermittency
