module

public import AnomalousScaling.Prelim.CountGeo.Variables
public import AnomalousScaling.Model.Core.Model
import AnomalousScaling.Prelim.Count.ShellColumns
import AnomalousScaling.Prelim.Count.ShellTails
import Homogenization.Probability.IndependentSums.GammaSigma.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Moments for the shell columns in AZ 05:276

Squaring the normalized size turns the Gaussian tail into an exponential
tail. Subtracting the logarithm of the lattice cardinality preserves the
additive dependence on the moment order and the scale difference.
-/

public section

open MeasureTheory Homogenization IndependentSums
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

theorem countZeta_square_moment (M : ABKModel d) (T : Finset ℤ) (x : Vec d)
    (l k : ℤ) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ ω, (countZeta M.gamma T ω x l k ^ (2 : ℕ)) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
      ENNReal.ofReal (1 + (d : ℝ) * Real.log 3 * (l - k).toNat + gammaMomentConst 1 * q) := by
  let n := (l - k).toNat
  let L : ℝ := 1 + (d : ℝ) * Real.log 3 * n
  let ζ (ω : ℤ → ShellField d) := countZeta M.gamma T ω x l k
  let Y (ω : ℤ → ShellField d) := max ((ζ ω).toReal ^ 2 - L) 0
  have hζ : Measurable ζ := measurable_countZeta M.gamma T x l k
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hYm : Measurable Y := ((hζ.ennreal_toReal.pow_const 2).sub_const L).max measurable_const
  have hY₀ (ω : ℤ → ShellField d) : 0 ≤ Y ω := le_max_right ..
  have htail : IsBigOWith M.P.toMeasure (gammaSigma 1) Y 1 := by
    rw [isBigOWith_gammaSigma_iff]
    intro t ht
    have hu : 1 ≤ Real.sqrt (L + t) := by
      exact (Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by linarith only [ht, hL])))
    have hsub : {ω | 1 * t < Y ω} ⊆ {ω | ENNReal.ofReal (Real.sqrt (L + t)) < ζ ω} := by
      intro ω hω
      by_contra! hle
      change ¬ ENNReal.ofReal (Real.sqrt (L + t)) < ζ ω at hle
      have hh := ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) (le_of_not_gt hle)
      have hs := pow_le_pow_left₀ ENNReal.toReal_nonneg hh 2
      rw [Real.sq_sqrt (by linarith only [ht, hL])] at hs
      change 1 * t < max ((ζ ω).toReal ^ 2 - L) 0 at hω
      exact (not_lt_of_ge (max_le (by linarith only [hs]) (by linarith only [ht]))) hω
    have hc : ((3 : ℝ) ^ d) ^ n = Real.exp (L - 1) := by
      rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos three_pos]
      congr 1
      dsimp only [L]
      push_cast
      ring
    have h := (measure_mono hsub).trans (pre_count_zeta_tail M T x l k (Real.sqrt (L + t)) hu)
    rw [Real.sq_sqrt (by linarith only [ht, hL]), ← show n = (l - k).toNat from rfl, hc,
      ← Real.exp_add, show L - 1 + -(L + t) = -1 - t by ring] at h
    change (M.P.toMeasure {ω | 1 * t < Y ω}).toReal ≤ _
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) h).trans (by
      rw [Real.rpow_one]
      exact Real.exp_le_exp.mpr (by linarith))
  have hq₀ := zero_lt_one.trans_le hq
  have hP := lintegral_rpow_le_of_isBigOWith_gammaSigma (σ := 1) (K := 1) (p := q)
    (by norm_num) (by norm_num) hq hY₀ hYm.aemeasurable htail
  have hDq : 0 ≤ gammaMomentConst 1 * q :=
    mul_nonneg (gammaMomentConst_pos (by norm_num : (0 : ℝ) < 1)).le hq₀.le
  rw [inv_one, Real.rpow_one, mul_one, ← ENNReal.ofReal_rpow_of_nonneg hDq hq₀.le] at hP
  have hrpow : q * (1 / q) = 1 := by field_simp
  have hYp := ENNReal.rpow_le_rpow hP (one_div_nonneg.2 hq₀.le)
  rw [← ENNReal.rpow_mul, hrpow, ENNReal.rpow_one] at hYp
  have hsum : ∀ ω, ζ ω ^ (2 : ℕ) ≤ ENNReal.ofReal L + ENNReal.ofReal (Y ω) := by
    intro ω
    have hz : ENNReal.ofReal (ζ ω).toReal = ζ ω := ENNReal.ofReal_toReal
      (countZeta_lt_top M.gamma T ω x l k).ne
    rw [← hz, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← ENNReal.ofReal_add
      (zero_le_one.trans hL) (hY₀ ω)]
    exact ENNReal.ofReal_le_ofReal (by
      have h := le_max_left ((ζ ω).toReal ^ 2 - L) (0 : ℝ)
      linarith only [h])
  calc
    _ ≤ (∫⁻ ω, (ENNReal.ofReal L + ENNReal.ofReal (Y ω)) ^ q ∂M.P.toMeasure) ^ (1 / q) :=
      ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (hsum ω) hq₀.le)
        (one_div_nonneg.2 hq₀.le)
    _ ≤ (∫⁻ _ω : ℤ → ShellField d, ENNReal.ofReal L ^ q ∂M.P.toMeasure) ^ (1 / q) +
        (∫⁻ ω, (ENNReal.ofReal (Y ω)) ^ q ∂M.P.toMeasure) ^ (1 / q) :=
      ENNReal.lintegral_Lp_add_le measurable_const.aemeasurable hYm.ennreal_ofReal.aemeasurable hq
    _ ≤ _ := by
      change _ ≤ ENNReal.ofReal (L + gammaMomentConst 1 * q)
      rw [lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul, hrpow, ENNReal.rpow_one,
        ENNReal.ofReal_add (zero_le_one.trans hL) hDq]
      refine add_le_add_right ?_ _
      have he (ω : ℤ → ShellField d) : ENNReal.ofReal (Y ω) ^ q = ENNReal.ofReal (Y ω ^ q) :=
        ENNReal.ofReal_rpow_of_nonneg (hY₀ ω) hq₀.le
      simpa only [he] using hYp

/-- The order-q moment of the shell column in (D.3), after removing one
geometric row weight from the sum defining Ψ. -/
theorem pre_count_shell_column_moment (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ABKModel d) (T : Finset ℤ) (x : Vec d)
        (l k : ℤ) (q : ℝ), 1 ≤ q →
      (∫⁻ ω, (ENNReal.ofReal (M.gamma * (3 : ℝ) ^ (-(1 / 256 * |(l : ℝ) - k|))) *
        countZeta M.gamma T ω x l k ^ (2 : ℕ)) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
        ENNReal.ofReal (C * q * M.gamma) := by
  let D := gammaMomentConst 1
  let C := 1 + D + 256 * d
  have hD : 0 ≤ D := (gammaMomentConst_pos (by norm_num : (0 : ℝ) < 1)).le
  have hC : 1 ≤ C := by
    dsimp only [C]
    have hd : 0 ≤ (256 : ℝ) * d := by positivity
    linarith only [hD, hd]
  refine ⟨C, hC, fun M T x l k q hq ↦ ?_⟩
  let a := (3 : ℝ) ^ (-(1 / 256 * |(l : ℝ) - k|))
  let b := M.gamma * a
  let n := (l - k).toNat
  let L := 1 + (d : ℝ) * Real.log 3 * n + D * q
  have hq₀ := zero_lt_one.trans_le hq
  have hγ := M.shellPrefix.gamma_pos
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hb : 0 ≤ b := by dsimp [b, a]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have ha : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (neg_nonpos.2 (by positivity))
  have ha₀ : 0 ≤ a := by dsimp [a]; positivity
  have hn : (n : ℝ) ≤ |(l : ℝ) - k| := by
    rcases le_total k l with hk | hl
    · have hkl : (k : ℝ) ≤ l := by exact_mod_cast hk
      rw [abs_of_nonneg (sub_nonneg.2 hkl)]
      exact_mod_cast (Int.toNat_of_nonneg (sub_nonneg.2 hk)).le
    · rw [show n = 0 from Int.toNat_eq_zero.2 (sub_nonpos.2 hl), Nat.cast_zero]
      exact abs_nonneg _
  have he : a * (Real.log 3 * (n : ℝ)) ≤ 256 := by
    let u := 1 / 256 * |(l : ℝ) - k| * Real.log 3
    have hu : u ≤ Real.exp u := by linarith only [Real.add_one_le_exp u]
    have ha' : a = (Real.exp u)⁻¹ := by
      dsimp only [a, u]
      rw [Real.rpow_def_of_pos three_pos, ← Real.exp_neg]
      congr 1
      ring
    have h : Real.log 3 * (n : ℝ) / Real.exp u ≤ 256 :=
      (div_le_iff₀ (Real.exp_pos u)).2 (show Real.log 3 * (n : ℝ) ≤ 256 * Real.exp u by
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hlog)
        (show (0 : ℝ) ≤ 1 / 256 by norm_num)
      dsimp only [u] at hu
      linarith only [hu, hh, show (1 / 256 : ℝ) * (Real.log 3 * |(l : ℝ) - k|) =
        1 / 256 * |(l : ℝ) - k| * Real.log 3 by ring])
    rw [ha', ← div_eq_inv_mul]
    exact h
  have hbudget : a * L ≤ C * q := by
    have hA := mul_le_of_le_one_left (show 0 ≤ 1 + D * q by positivity) ha
    have hB := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) d)
    have hQ := mul_le_mul_of_nonneg_left hq (show 0 ≤ 1 + (d : ℝ) * 256 by positivity)
    dsimp only [L, C]
    nlinarith only [hA, hB, hQ, ha₀]
  change (∫⁻ ω, (ENNReal.ofReal b * countZeta M.gamma T ω x l k ^ (2 : ℕ)) ^ q
    ∂M.P.toMeasure) ^ (1 / q) ≤ _
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hq₀.le]
  rw [lintegral_const_mul _ (((measurable_countZeta M.gamma T x l k).pow_const (2 : ℕ)).pow_const q),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq₀.le),
    ← ENNReal.rpow_mul, show q * (1 / q) = 1 by field_simp, ENNReal.rpow_one]
  refine (mul_le_mul_right (countZeta_square_moment M T x l k hq) _).trans ?_
  rw [← ENNReal.ofReal_mul hb]
  exact ENNReal.ofReal_le_ofReal (calc
    b * L = M.gamma * (a * L) := by dsimp only [b]; ring
    _ ≤ M.gamma * (C * q) := mul_le_mul_of_nonneg_left hbudget hγ.le
    _ = _ := by ring)

end AnomalousScaling
