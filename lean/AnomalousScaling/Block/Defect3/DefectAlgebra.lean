module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import AnomalousScaling.Block.Defect3.EnergyMoment
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Products in the cell-defect moment

The decaying error multiplies the local energy. At the forcing index
the error can be bounded uniformly by its stronger infrared moment.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Block

/-- Uniform control of the infrared profile. -/
theorem blk_error_profile_le {K γ : ℝ} (hK : 0 < K) (hγ : γ ≤ 1) (t : ℕ) :
    (1 + (t : ℝ)) * Real.exp (-(t : ℝ) / K) + Real.sqrt γ ≤ K + 2 := by
  let a := (t : ℝ) / K
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hp := Real.add_one_le_exp a
  have he := Real.exp_pos (-a)
  have he1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h := mul_le_mul_of_nonneg_right (show a ≤ Real.exp a by linarith) he.le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  have h' := mul_le_mul_of_nonneg_left h hK.le
  have hc : K * a = (t : ℝ) := by dsimp only [a]; field_simp
  rw [← mul_assoc, hc, mul_one] at h'
  rw [show -(t : ℝ) / K = -a by simp [a, neg_div], add_mul, one_mul]
  linarith only [he1, h', Real.sqrt_le_one.2 hγ]

/-- The three summands in AZ (e.blk.r) have the claimed combined moment
once the forcing and comparison moments are available. -/
theorem blk_defect_moment_of_factors {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {q γ A B v P : ℝ} {g : ℕ}
    (hq : 2 ≤ q) (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hv : 0 ≤ v) (hP : 1 ≤ P)
    (hsmall : 4 * q * γ ≤ 1) (E H T F G Q : Ω → ℝ)
    (hE : eLpNorm E (ENNReal.ofReal (2 * q)) μ ≤ ENNReal.ofReal (A * Real.sqrt (2 * q * γ) * v))
    (hH : eLpNorm H (ENNReal.ofReal (4 * q)) μ ≤ ENNReal.ofReal (A * Real.sqrt (4 * q * γ)))
    (hT : eLpNorm T (ENNReal.ofReal (2 * q)) μ ≤ ENNReal.ofReal B)
    (hF : eLpNorm F (ENNReal.ofReal (2 * q)) μ ≤
      ENNReal.ofReal (B * Real.sqrt ((2 * q + g) * γ) * (1 + (g : ℝ)) ^ (3 / 2 : ℝ) * P))
    (hG : eLpNorm G (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (B * q * γ * (1 + (g : ℝ)) ^ (5 / 2 : ℝ)))
    (hQ : ∀ᵐ ω ∂μ, ‖Q ω‖ ≤ E ω * T ω + H ω * (1 + H ω) * F ω + G ω)
    (hQm : AEStronglyMeasurable Q μ) :
    eLpNorm Q (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (2 * A * B * Real.sqrt (q * γ) * v +
        (4 * A * (1 + A) * B + B) * (q * γ) * (1 + (g : ℝ)) ^ (5 / 2 : ℝ) * P) := by
  have hq0 : 0 < q := by linarith
  let S := Real.sqrt (q * γ)
  let a := A * Real.sqrt (4 * q * γ)
  let b := B * Real.sqrt ((2 * q + (g : ℝ)) * γ) * (1 + (g : ℝ)) ^ (3 / 2 : ℝ) * P
  let K := (1 + (g : ℝ)) ^ (5 / 2 : ℝ)
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hK0 : 0 ≤ K := by dsimp only [K]; positivity
  have hS4 : Real.sqrt (4 * q * γ) = 2 * S := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
  have hS2 : Real.sqrt (2 * q * γ) ≤ 2 * S := by
    rw [← hS4]
    exact Real.sqrt_le_sqrt (by nlinarith only [mul_nonneg hq0.le hγ])
  have haA : a ≤ A := by
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 hsmall) hA).trans_eq ?_
    ring
  have h1 : eLpNorm (fun ω : Ω ↦ (1 : ℝ)) (ENNReal.ofReal (4 * q)) μ = 1 := by
    rw [eLpNorm_const _ (ENNReal.ofReal_ne_zero_iff.2 (by positivity)) (IsProbabilityMeasure.ne_zero μ)]
    simp
  have h1H : eLpNorm (fun ω ↦ 1 + H ω) (ENNReal.ofReal (4 * q)) μ ≤ ENNReal.ofReal (1 + a) := by
    rw [ENNReal.ofReal_add zero_le_one ha, ENNReal.ofReal_one]
    exact (eLpNorm_add_le (ENNReal.one_le_ofReal.2 (by linarith : 1 ≤ 4 * q))).trans
      (add_le_add (le_of_eq h1) hH)
  have hHH : eLpNorm (fun ω ↦ H ω * (1 + H ω)) (ENNReal.ofReal (2 * q)) μ ≤
      ENNReal.ofReal (a * (1 + a)) := by
    refine blk_eLpNorm_mul_le (by positivity : 0 < 2 * q) ?_ ?_ ha
    · convert hH using 2; ring_nf
    · convert h1H using 2; ring_nf
  have hET := blk_eLpNorm_mul_le hq0 hE hT (by positivity)
  have hHF := blk_eLpNorm_mul_le hq0 hHH hF (by positivity)
  have hET' : eLpNorm (fun ω ↦ E ω * T ω) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (2 * A * B * S * v) := by
    refine hET.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ (A * (2 * S) * v) * B := by gcongr
      _ = _ := by ring
  have hFroot : Real.sqrt ((2 * q + (g : ℝ)) * γ) ≤ 2 * S * Real.sqrt (1 + (g : ℝ)) := by
    rw [← hS4, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [mul_right_comm (4 * q)]
    apply mul_le_mul_of_nonneg_right _ hγ
    nlinarith only [hq, Nat.cast_nonneg (α := ℝ) g,
      mul_nonneg (show 0 ≤ 4 * q - 1 by linarith) (Nat.cast_nonneg (α := ℝ) g)]
  have hpow : Real.sqrt (1 + (g : ℝ)) * (1 + (g : ℝ)) ^ (3 / 2 : ℝ) ≤ K := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by norm_num)
  have hHF' : eLpNorm (fun ω ↦ H ω * (1 + H ω) * F ω) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (4 * A * (1 + A) * B * (q * γ) * K * P) := by
    refine hHF.trans (ENNReal.ofReal_le_ofReal ?_)
    change a * (1 + a) * b ≤ _
    have ha' : a = 2 * A * S := by dsimp only [a]; rw [hS4]; ring
    calc
      _ ≤ a * (1 + A) * (B * (2 * S * Real.sqrt (1 + (g : ℝ))) *
          (1 + (g : ℝ)) ^ (3 / 2 : ℝ) * P) := by dsimp only [b]; gcongr
      _ = (4 * A * (1 + A) * B * (q * γ) * P) *
          (Real.sqrt (1 + (g : ℝ)) * (1 + (g : ℝ)) ^ (3 / 2 : ℝ)) := by
        rw [ha']
        have hs := Real.sq_sqrt (show 0 ≤ q * γ by positivity)
        change S ^ 2 = q * γ at hs
        linear_combination
          (4 * A * (1 + A) * B * (Real.sqrt (1 + (g : ℝ)) * (1 + (g : ℝ)) ^ (3 / 2 : ℝ)) * P) * hs
      _ ≤ _ := (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by ring)
  have hG' := hG.trans (ENNReal.ofReal_le_ofReal
    (le_mul_of_one_le_right (show 0 ≤ B * q * γ * K by positivity) hP))
  let r := ENNReal.ofReal q
  refine (eLpNorm_mono_ae_real (g := fun ω ↦ E ω * T ω + H ω * (1 + H ω) * F ω + G ω)
    hQm hQ).trans ?_
  have hqr : 1 ≤ r := ENNReal.one_le_ofReal.2 (by linarith)
  refine ((eLpNorm_add_le hqr).trans (add_le_add
    ((eLpNorm_add_le hqr).trans (add_le_add hET' hHF')) hG')).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end AnomalousScaling.Block
