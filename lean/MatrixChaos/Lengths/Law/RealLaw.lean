module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Real moment generating functions and multiplicative moments -/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped NNReal

namespace MatrixChaos.Lengths

/-- Positive random variables with the Gaussian exponential moments have Gaussian logarithms. -/
theorem hasLaw_log_of_rpow_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hpos : ∀ᵐ ω ∂P, 0 < X ω) {m : ℝ} {v : ℝ≥0}
    (hm : ∀ p : ℝ, Integrable (fun ω => X ω ^ p) P ∧
      (∫ ω, X ω ^ p ∂P) = Real.exp (m * p + v * p ^ 2 / 2)) :
    HasLaw (fun ω => Real.log (X ω)) (gaussianReal m v) P := by
  let L := fun ω => Real.log (X ω)
  have hL : AEMeasurable L P := Real.measurable_log.comp_aemeasurable hX
  have he (p : ℝ) : (fun ω => Real.exp (p * L ω)) =ᵐ[P] fun ω => X ω ^ p :=
    hpos.mono fun ω hω => by
      change Real.exp (p * Real.log (X ω)) = X ω ^ p
      rw [Real.rpow_def_of_pos hω, mul_comm]
  have hmgf : mgf L P = mgf id (gaussianReal m v) := by
    funext p
    rw [mgf_id_gaussianReal]
    exact (integral_congr_ae (he p)).trans (hm p).2
  have hset : integrableExpSet L P = Set.univ := by
    ext p
    simp only [Set.mem_univ, iff_true]
    exact (hm p).1.congr (he p).symm
  refine ⟨hL, ?_⟩
  have h := eqOn_complexMGF_of_mgf hmgf
  have hcomplex : complexMGF L P = complexMGF id (gaussianReal m v) := by
    funext z
    apply h
    simp [hset]
  simpa only [Measure.map_id] using
    Measure.ext_of_complexMGF_eq hL aemeasurable_id hcomplex

/-- A multiplicative function on nonnegative time is determined by its small-time expansion. -/
theorem eq_exp_of_mul_and_small_time {f : ℝ≥0 → ℝ} {a C : ℝ}
    (hmul : ∀ s t, f (s + t) = f s * f t)
    (hexp : ∀ t : ℝ≥0, t ≤ 1 → |f t - 1 - (t : ℝ) * a| ≤ C * (t : ℝ) ^ (3 / 2 : ℝ))
    (t : ℝ≥0) : f t = Real.exp (a * t) := by
  have hz : f 0 = 1 := by
    have h := hexp 0 zero_le_one
    simp only [NNReal.coe_zero, zero_mul, sub_zero, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0),
      mul_zero, abs_nonpos_iff, sub_eq_zero] at h
    exact h
  have hpow (x : ℝ≥0) (n : ℕ) : f (n • x) = f x ^ n := by
    induction n with
    | zero => simpa only [zero_nsmul, pow_zero] using hz
    | succ n ih => rw [succ_nsmul, hmul, ih, pow_succ]
  let u := fun n : ℕ => t / (n : ℝ≥0)
  have hn : ∀ᶠ n : ℕ in atTop, 0 < n ∧ t ≤ (n : ℝ≥0) := by
    obtain ⟨N, hN⟩ := exists_nat_ge t
    filter_upwards [eventually_ge_atTop (max 1 N)] with n hn
    exact ⟨(le_max_left 1 N).trans hn, hN.trans (Nat.cast_le.mpr ((le_max_right 1 N).trans hn))⟩
  have hu : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 0) := by
    simpa only [u, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_mul, NNReal.coe_inv, div_eq_mul_inv, mul_zero, Function.comp_apply] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).const_mul (t : ℝ)
  have hn_u : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (u n : ℝ) = t := by
    filter_upwards [hn] with n hn
    simp only [u, NNReal.coe_div, NNReal.coe_natCast]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.1.ne')
  have hdiff : Tendsto (fun n : ℕ => (n : ℝ) * (f (u n) - 1) - a * t) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n => C * (t : ℝ) * (u n : ℝ) ^ (1 / 2 : ℝ))
    · filter_upwards [hn, hn_u] with n hn hnu
      have h := hexp (u n) ((div_le_iff₀ (Nat.cast_pos.mpr hn.1)).2 (by simpa using hn.2))
      rw [show (n : ℝ) * (f (u n) - 1) - a * t =
          n * (f (u n) - 1 - (u n : ℝ) * a) by linear_combination a * hnu]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq ?_
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add' (NNReal.coe_nonneg _) (by norm_num), Real.rpow_one]
      calc
        _ = C * ((n : ℝ) * (u n : ℝ)) * (u n : ℝ) ^ (1 / 2 : ℝ) := by ring
        _ = _ := by rw [hnu]
    · simpa only [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero] using
        (hu.rpow_const (by right; norm_num : (0 : ℝ) ≠ 0 ∨ 0 ≤ (1 / 2 : ℝ))).const_mul
          (C * (t : ℝ))
  have hs : Tendsto (fun n : ℕ => (n : ℝ) * (f (u n) - 1)) atTop (𝓝 (a * t)) :=
    tendsto_sub_nhds_zero_iff.mp hdiff
  have hl := Real.tendsto_one_add_pow_exp_of_tendsto hs
  refine tendsto_nhds_unique tendsto_const_nhds (hl.congr' ?_)
  filter_upwards [hn] with n hn
  rw [show 1 + (f (u n) - 1) = f (u n) by ring, ← hpow, nsmul_eq_mul]
  congr 1
  dsimp only [u]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.1.ne')

end MatrixChaos.Lengths
