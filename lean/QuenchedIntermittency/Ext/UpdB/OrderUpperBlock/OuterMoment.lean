module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.OuterColumn
public import AnomalousScaling.Frozen.Defs.IsShellModel
import AnomalousScaling.Prelim.Count.ShellColumns
import AnomalousScaling.Prelim.Count.ShellMoments
import AnomalousScaling.Prelim.HomogModel.ErrorBounds
import AnomalousScaling.TwoLevel.WindowAB.CubicMaximum

/-! # Measurability and moments of the column `b`

For Steps 5e and 5f(c) of Section 11 (`sections/12-order.tex:225–226, 246`): the column `b` of the
shells above a cube has `L^q` norm at most `C(d) √(q γ)`, on every cube and for every `q ≥ 1`.
-/

public section

open MeasureTheory Homogenization
open Homogenization.IndependentSums
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency.OrderBlock

variable {d : ℕ}

theorem measurable_outerColumn (γ : ℝ) (x : Vec d) (l : ℤ) :
    Measurable fun ω ↦ outerColumn γ ω x l := by
  unfold outerColumn
  exact (Measurable.tsum fun n : ℕ ↦
    (measurable_countZeta γ ∅ x l (l + n + 1)).const_mul _).const_mul _

/-- The moments of the size of a shell on a cube. -/
theorem eLpNorm_countZeta_le (M : ABKModel d) (x : Vec d) (l k : ℤ) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun ω ↦ countZeta M.gamma ∅ ω x l k) (ENNReal.ofReal q) M.P.toMeasure ≤
      ENNReal.ofReal √(1 + (d : ℝ) * Real.log 3 * (l - k).toNat + gammaMomentConst 1 * q) := by
  have hg : 0 ≤ gammaMomentConst 1 := (gammaMomentConst_pos one_pos).le
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hm := measurable_countZeta M.gamma ∅ x l k
  refine (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal
    (show q ≤ 2 * q by linarith only [hq₀]))).trans ?_
  have h2q : 0 < 2 * q := by positivity
  have hmom := countZeta_square_moment M ∅ x l k hq
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 h2q).ne' ENNReal.ofReal_ne_top
    hm.aestronglyMeasurable, ENNReal.toReal_ofReal h2q.le]
  simp only [enorm_eq_self, ENNReal.rpow_mul, ENNReal.rpow_ofNat]
  rw [show 1 / (2 * q) = 1 / q * (1 / 2) by field_simp, ENNReal.rpow_mul]
  refine (ENNReal.rpow_le_rpow hmom (by norm_num)).trans_eq ?_
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]

/-- The size of a shell above the scale of the cube has `L^q` norm at most `C √q`. -/
theorem exists_eLpNorm_countZeta_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (d : ℕ) (M : ABKModel d) (x : Vec d) (l k : ℤ), l ≤ k → ∀ q : ℝ, 1 ≤ q →
      eLpNorm (fun ω ↦ countZeta M.gamma ∅ ω x l k) (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt q) := by
  have hg : 0 ≤ gammaMomentConst 1 := (gammaMomentConst_pos one_pos).le
  refine ⟨√(1 + gammaMomentConst 1), Real.one_le_sqrt.2 (le_add_of_nonneg_right hg),
    fun d M x l k hlk q hq ↦ (eLpNorm_countZeta_le M x l k hq).trans
      (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [show (l - k).toNat = 0 by omega, Nat.cast_zero, mul_zero, add_zero,
    ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (by linarith only [hq])

/-- The weights of the column `b` decay geometrically. -/
theorem outerWeight_le {γ : ℝ} (hγ : γ ≤ 1 / 4) (n : ℕ) :
    (3 : ℝ) ^ (-((1 - γ) * ((n : ℝ) + 1))) ≤ (1 / 2) ^ (n + 1) := by
  have h₁ : (3 : ℝ) ^ (-(3 / 4) : ℝ) ≤ 1 / 2 := by
    refine le_of_pow_le_pow_left₀ four_ne_zero (by norm_num) ?_
    rw [← Real.rpow_mul_natCast zero_le_three]
    norm_num
  refine le_trans ?_ (pow_le_pow_left₀ (Real.rpow_nonneg zero_le_three _) h₁ (n + 1))
  rw [← Real.rpow_mul_natCast zero_le_three]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have h₂ := mul_le_mul_of_nonneg_right hγ (show (0 : ℝ) ≤ n + 1 by positivity)
  push_cast
  linarith only [h₂]

/-- `‖b‖_{L^q} ≤ C √(q γ)`. -/
theorem exists_eLpNorm_outerColumn_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (d : ℕ) (M : ABKModel d) (x : Vec d) (l : ℤ), ∀ q : ℝ, 1 ≤ q →
      eLpNorm (fun ω ↦ outerColumn M.gamma ω x l) (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt (q * M.gamma)) := by
  obtain ⟨C, hC, hζ⟩ := exists_eLpNorm_countZeta_le
  refine ⟨C, hC, fun d M x l q hq ↦ ?_⟩
  have hγ := M.shellPrefix.gamma_pos
  have hγ₁ := M.shellPrefix.gamma_le_quarter
  let c (n : ℕ) : ℝ := (3 : ℝ) ^ (-((1 - M.gamma) * ((n : ℝ) + 1)))
  have hc (n : ℕ) : 0 ≤ c n := Real.rpow_nonneg zero_le_three _
  have hcg (n : ℕ) : c n ≤ (1 / 2) ^ (n + 1) := outerWeight_le hγ₁ n
  have hs := Real.sqrt_nonneg M.gamma
  have hterm (n : ℕ) : eLpNorm (fun ω ↦ ENNReal.ofReal (Real.sqrt M.gamma * c n) *
      countZeta M.gamma ∅ ω x l (l + n + 1)) (ENNReal.ofReal q) M.P.toMeasure ≤
      ENNReal.ofReal (C * Real.sqrt (q * M.gamma) * (1 / 2) ^ (n + 1)) := by
    have h₀ : 0 ≤ Real.sqrt M.gamma * c n := mul_nonneg hs (hc n)
    have h₁ : eLpNorm (fun ω ↦ ENNReal.ofReal (Real.sqrt M.gamma * c n) *
        countZeta M.gamma ∅ ω x l (l + n + 1)) (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (Real.sqrt M.gamma * c n) *
          eLpNorm (fun ω ↦ countZeta M.gamma ∅ ω x l (l + n + 1)) (ENNReal.ofReal q)
            M.P.toMeasure :=
      eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := (Real.sqrt M.gamma * c n).toNNReal)
        ((measurable_countZeta M.gamma ∅ x l (l + n + 1)).const_mul _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ le_of_eq (by simp only [enorm_eq_self]; rfl)) _
    refine h₁.trans ((mul_le_mul_right (hζ d M x l (l + n + 1) (by omega) q hq) _).trans ?_)
    rw [← ENNReal.ofReal_mul h₀, Real.sqrt_mul (zero_le_one.trans hq)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₂ := mul_le_mul_of_nonneg_left (hcg n)
      (show 0 ≤ C * (Real.sqrt q * Real.sqrt M.gamma) by positivity)
    linarith only [h₂]
  have e (ω : ℤ → ShellField d) : outerColumn M.gamma ω x l = ∑' n : ℕ,
      ENNReal.ofReal (Real.sqrt M.gamma * c n) * countZeta M.gamma ∅ ω x l (l + n + 1) := by
    rw [outerColumn, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [ENNReal.ofReal_mul hs, mul_assoc]
  simp only [e]
  refine (TwoLevel.windowAB_eLpNorm_tsum_le
    (fun n : ℕ ↦ (measurable_countZeta M.gamma ∅ x l (l + n + 1)).const_mul _)
    (ENNReal.one_le_ofReal.2 hq) ENNReal.ofReal_ne_top).trans ?_
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  have hsum : HasSum (fun n : ℕ ↦ C * Real.sqrt (q * M.gamma) * (1 / 2 : ℝ) ^ (n + 1))
      (C * Real.sqrt (q * M.gamma)) := by
    convert hasSum_geometric_two.mul_left (C * Real.sqrt (q * M.gamma) / 2) using 1
    · funext n
      ring
    · ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum.summable, hsum.tsum_eq]

/-- The column `b` is almost surely finite. -/
theorem ae_outerColumn_ne_top (M : ABKModel d) (x : Vec d) (l : ℤ) :
    ∀ᵐ ω ∂M.P.toMeasure, outerColumn M.gamma ω x l ≠ ∞ := by
  obtain ⟨C, -, h⟩ := exists_eLpNorm_outerColumn_le
  have h₁ := (h d M x l 1 le_rfl).trans_lt ENNReal.ofReal_lt_top
  have hm := measurable_outerColumn M.gamma x l
  rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable] at h₁
  simp only [enorm_eq_self] at h₁
  exact (ae_lt_top hm h₁.ne).mono fun ω hω ↦ hω.ne

end QuenchedIntermittency.OrderBlock
