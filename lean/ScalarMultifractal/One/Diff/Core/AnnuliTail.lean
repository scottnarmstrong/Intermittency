module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import ScalarMultifractal.One.Diff.Core.Annuli
import Mathlib.Analysis.SpecificLimits.Basic
import ScalarMultifractal.One.Diff.Core.CubeTail

/-! # The tail of the annular variables

Source: `sections/14b-one.tex:405`. If the weighted sum `Z_ι(w)` is larger than `u`, one of the cubes at
the depth `n + 1` below `ι` has `E_Q²` larger than a multiple of `u 3^{s(n+1)/2}`; the growth of this
level pays for the number of cubes of that depth. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Core

/-- If a weighted sum exceeds `u`, one of its terms exceeds its share of `u`. -/
theorem exists_lt_of_lt_tsum {ι : Type*} {w f t : ι → ℝ≥0∞} {u : ℝ≥0∞} (h : u < ∑' i, w i * f i)
    (ht : ∑' i, w i * t i ≤ u) : ∃ i, t i < f i := by
  by_contra! hn
  exact ((ENNReal.tsum_le_tsum fun i ↦ mul_le_mul_right (hn i) _).trans ht).not_gt h

/-- Weights: with `a = 3^{-s/2}` and `S = ∑_n a^{n+1}`, the level at the depth `n + 1` is
`(u/S) a^{-(n+1)}`. -/
private theorem tsum_levels {a u : ℝ} (ha : 0 < a) (ha1 : a < 1) (hu : 0 ≤ u) :
    ∑' n : ℕ, ENNReal.ofReal (a ^ (2 * (n + 1))) *
      ENNReal.ofReal (u * ((1 - a) / a) * (a ^ (n + 1))⁻¹) ≤ ENNReal.ofReal u := by
  have h1 (n : ℕ) : ENNReal.ofReal (a ^ (2 * (n + 1))) *
      ENNReal.ofReal (u * ((1 - a) / a) * (a ^ (n + 1))⁻¹) = ENNReal.ofReal (u * (1 - a) * a ^ n) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [two_mul, pow_add, pow_succ]
    field_simp
  have ha2 : 0 < 1 - a := sub_pos.2 ha1
  simp only [h1]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
    ((summable_geometric_of_lt_one ha.le ha1).mul_left _), tsum_mul_left,
    tsum_geometric_of_lt_one ha.le ha1]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp

/-- **The tail of `Z_ι(w)`**: `P[Z_ι(w) > u] ≤ C exp(-(c/γ) u^{1/4})` for `u ≥ u₀`. -/
theorem exists_annularError_tail (d : ℕ) [NeZero d] {cstar u₀ : ℝ} (hcstar : 0 < cstar)
    (hu₀ : 0 < u₀) :
    ∃ C c γ₀ : ℝ, 1 ≤ C ∧ 0 < c ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
      IsRotationInvariant M → γ ≤ γ₀ → ∀ (T : Finset ℤ) (w : Vec d) (ι : ℤ) (u : ℝ), u₀ ≤ u →
        M.P.toMeasure {ω | ENNReal.ofReal u < annularError M T w ι ω} ≤
          ENNReal.ofReal (C * Real.exp (-(c / γ * u ^ (1 / 4 : ℝ)))) := by
  set a : ℝ := 3 ^ (-(1 / 512) : ℝ) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hpow (n : ℕ) : (3 : ℝ) ^ (-(1 / 256 * ((n : ℝ) + 1))) = a ^ (2 * (n + 1)) := by
    rw [ha, ← Real.rpow_mul_natCast (by norm_num)]
    congr 1; push_cast; ring
  set b := (1 - a) / a with hb
  have hb0 : 0 < b := div_pos (sub_pos.2 ha1) ha0
  obtain ⟨c, γ₀, hc, hγ₀, H⟩ := exists_errorSq_tail d (s := 1 / 256) (u₀ := u₀ * b) hcstar
    (by norm_num) (by norm_num) (by positivity)
  -- the growth of the levels
  set κ := Real.log a⁻¹ / 4 with hκ
  have hκ0 : 0 < κ := div_pos (Real.log_pos (one_lt_inv_iff₀.2 ⟨ha0, ha1⟩)) (by norm_num)
  have hgrow (n : ℕ) : 1 + κ * (n + 1) ≤ ((a ^ (n + 1))⁻¹) ^ (1 / 4 : ℝ) := by
    rw [Real.rpow_def_of_pos (by positivity), ← inv_pow, Real.log_pow]
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [hκ]; push_cast; linarith
  set q := c * b ^ (1 / 4 : ℝ) with hq
  have hq0 : 0 < q := by positivity
  set K : ℝ := (d + 1) * Real.log 3 with hK
  have hK0 : 0 < K := by have := Real.log_pos (show (1 : ℝ) < 3 by norm_num); positivity
  refine ⟨3 * 27 ^ d * (2 * 9 ^ d), q, min γ₀ (q * u₀ ^ (1 / 4 : ℝ) * κ / K), ?_, hq0,
    lt_min hγ₀ (by positivity), fun γ M hM hR hγ T w ι u hu ↦ ?_⟩
  · have h1 : (1 : ℝ) ≤ 27 ^ d := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ 9 ^ d := one_le_pow₀ (by norm_num)
    nlinarith
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hu0 : 0 < u := hu₀.trans_le hu
  set g := q / γ * u ^ (1 / 4 : ℝ) with hg
  have hgK : K ≤ g * κ := by
    have h1 := (le_div_iff₀ hK0).1 (hγ.trans (min_le_right _ _))
    have h2 : u₀ ^ (1 / 4 : ℝ) ≤ u ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hu₀.le hu (by norm_num)
    rw [hg, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hγ0, mul_comm K]
    exact h1.trans (by gcongr)
  have hg0 : 0 ≤ g := by positivity
  let E (n : ℕ) (y : Vec d) := {ω | u * b * (a ^ (n + 1))⁻¹ < homogErrorS (1 / 256) 1 y (ι - 1 - n)
    (coeffField M.nu (ι - 1 - n - 2) ω) (sigmaBar M (ι - 1 - n - 2)) ^ 2}
  have hfin (n : ℕ) := ncard_wideCentres_le T w ι (ι - 1 - n)
  have hsub : {ω | ENNReal.ofReal u < annularError M T w ι ω} ⊆
      ⋃ n : ℕ, ⋃ y ∈ (hfin n).1.toFinset, E n y := by
    intro ω hω
    have hω' : ENNReal.ofReal u < annularError M T w ι ω := hω
    simp only [annularError, hpow] at hω'
    obtain ⟨n, hn⟩ := exists_lt_of_lt_tsum hω' (tsum_levels ha0 ha1 hu0.le)
    simp only [lt_iSup_iff] at hn
    obtain ⟨y, hy, hlt⟩ := hn
    exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion₂.2 ⟨y, (hfin n).1.mem_toFinset.2 hy,
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 hlt⟩⟩
  have hE (n : ℕ) (y : Vec d) : M.P.toMeasure (E n y) ≤
      ENNReal.ofReal (2 * 9 ^ d * Real.exp (-(g * (1 + κ * (n + 1))))) := by
    have h1 : u₀ * b ≤ u * b * (a ^ (n + 1))⁻¹ := by
      refine (mul_le_mul_of_nonneg_right hu hb0.le).trans (le_mul_of_one_le_right (by positivity) ?_)
      exact (one_le_inv₀ (by positivity)).2 (pow_le_one₀ ha0.le ha1.le)
    refine (H γ M hM hR (hγ.trans (min_le_left _ _)) y (ι - 1 - n) _ h1).trans
      (ENNReal.ofReal_le_ofReal ?_)
    gcongr 2 * 9 ^ d * ?_
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hu0.le hb0.le]
    calc g * (1 + κ * (n + 1)) ≤ g * ((a ^ (n + 1))⁻¹) ^ (1 / 4 : ℝ) := by gcongr; exact hgrow n
      _ = _ := by rw [hg, hq]; ring
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  have hterm (n : ℕ) : M.P.toMeasure (⋃ y ∈ (hfin n).1.toFinset, E n y) ≤
      ENNReal.ofReal (3 * 27 ^ d * (2 * 9 ^ d) * Real.exp (-g) * ((1 / 3) * (1 / 3) ^ n)) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun y _ ↦
      hE n y).trans ?_)
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := (hfin n).2
    have h6 : ι - (ι - 1 - (n : ℤ)) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [congrArg (fun k : ℤ ↦ (3 : ℝ) ^ ((d : ℤ) * k)) h6, zpow_mul, zpow_natCast, zpow_natCast,
      Set.ncard_eq_toFinset_card _ (hfin n).1] at h1
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    have h2 : ((3 : ℝ) ^ d) ^ (n + 1) * Real.exp (-(g * (1 + κ * (n + 1)))) ≤
        Real.exp (-g) * ((1 / 3) * (1 / 3) ^ n) := by
      have h3 : ((3 : ℝ) ^ d) ^ (n + 1) = Real.exp (d * Real.log 3 * (n + 1)) := by
        rw [Real.exp_mul, mul_comm, Real.exp_mul, Real.exp_log three_pos, Real.rpow_natCast]
        norm_cast
      have h4 : (1 / 3 : ℝ) * (1 / 3) ^ n = Real.exp (-(Real.log 3 * (n + 1))) := by
        rw [← pow_succ', one_div, inv_pow, Real.exp_neg, Real.exp_mul, Real.exp_log three_pos]
        norm_cast
      rw [h3, h4, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h5 : K * ((n : ℝ) + 1) ≤ g * κ * (n + 1) := by gcongr
      rw [hK] at h5
      linarith
    calc _ = 3 * 27 ^ d * (2 * 9 ^ d) *
          (((3 : ℝ) ^ d) ^ (n + 1) * Real.exp (-(g * (1 + κ * (n + 1))))) := by ring
      _ ≤ _ := by rw [mul_assoc _ (Real.exp (-g))]; gcongr
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
    (((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).mul_left _),
    tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) (by norm_num))

end ScalarMultifractal.One.Diff.Core
