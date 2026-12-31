module

public import MatrixChaos.Frozen.Defs.noiseRho
public import MatrixChaos.Frozen.Defs.chatAExp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The time integral and normalization in the cube moment estimate,
`sections/10-pf-noise.tex:46–48`. -/

public section

open MeasureTheory
open scoped NNReal

namespace MatrixChaos.Noise

/-- The time integral for the variance budget is at most a constant times `ρ²`. -/
theorem integral_exp_noiseTime_le {d : ℕ} {γ : ℝ} (hdγ : (d : ℝ) ≤ γ) (v : ℝ≥0) :
    (∫ u in (0 : ℝ)..(v : ℝ), Real.exp ((γ - d) * u)) ≤
      (if γ = d then 1 else (γ - d)⁻¹) * noiseRho d γ v ^ 2 := by
  by_cases h : γ = d
  · rw [noiseRho, ite_eq_left h, ite_eq_left h, Real.sq_sqrt v.coe_nonneg]
    simp [h]
  · have hc : 0 < γ - d := sub_pos.mpr (hdγ.lt_of_ne (Ne.symm h))
    have hI := intervalIntegral.integral_comp_mul_left
      (f := Real.exp) (a := 0) (b := (v : ℝ)) hc.ne'
    rw [mul_zero, integral_exp, Real.exp_zero] at hI
    rw [hI, noiseRho, ite_eq_right h, ite_eq_right h, sq, ← Real.exp_add]
    simp only [smul_eq_mul]
    rw [show (γ - d) * (v : ℝ) / 2 + (γ - d) * (v : ℝ) / 2 = (γ - d) * (v : ℝ) by ring]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (inv_nonneg.mpr hc.le)

private theorem noiseRho_shift_le {d : ℕ} {γ : ℝ} {s t : ℝ≥0} (hs : s ≤ t) :
    noiseRho d γ (t - s) ≤ Real.exp (-(γ - d) * s / 2) * noiseRho d γ t := by
  by_cases h : γ = d
  · simp only [noiseRho, h, sub_self, neg_zero, zero_mul, zero_div, Real.exp_zero, one_mul]
    exact Real.sqrt_le_sqrt (NNReal.coe_le_coe.2 tsub_le_self)
  · simp only [noiseRho, ite_eq_right h, ← Real.exp_add, NNReal.coe_sub hs]
    apply le_of_eq
    congr 1
    ring

/-- Normalizing the variance budget by `ρ_t²` gives the cube exponent in line 48 of the proof, after
raising to (p/2). -/
theorem noiseCube_scale_le {d : ℕ} {γ p : ℝ} (hp : 0 ≤ p)
    {s t : ℝ≥0} (hs : s ≤ t) (ht : 0 < t) :
    (Real.exp ((2 * γ * chatAExp d p / p - 2 * d) * s) *
      (noiseRho d γ (t - s) / noiseRho d γ t) ^ 2) ^ (p / 2) ≤
      Real.exp ((γ * tensorB d (1 / 2) * p * (p - 2) - p * d) * s / 2) := by
  rcases hp.eq_or_lt with hp | hp
  · subst p
    simp
  have hr : 0 < noiseRho d γ t := by
    unfold noiseRho
    split
    · exact Real.sqrt_pos.2 (NNReal.coe_pos.2 ht)
    · exact Real.exp_pos _
  have hr' : 0 ≤ noiseRho d γ (t - s) := by
    unfold noiseRho
    split
    · exact Real.sqrt_nonneg _
    · exact Real.exp_nonneg _
  have hratio := (div_le_iff₀ hr).2 (noiseRho_shift_le (γ := γ) (d := d) hs)
  refine (Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hr' hr.le) hratio 2)
      (Real.exp_nonneg _)) (by positivity)).trans_eq ?_
  rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_mul]
  congr 1
  unfold chatAExp tensorAExp tensorA tensorC
  field_simp
  ring

/-- The left-endpoint sum of the variance rate on a uniform grid has the
same time bound as its integral. -/
theorem sum_exp_noiseTime_le {d : ℕ} {γ : ℝ} (hdγ : (d : ℝ) ≤ γ) (δ : ℝ≥0) (n : ℕ) :
    (∑ j ∈ Finset.range n, (δ : ℝ) * Real.exp ((γ - d) * (j * (δ : ℝ)))) ≤
      (if γ = d then 1 else (γ - d)⁻¹) * noiseRho d γ (n * δ) ^ 2 := by
  let f (u : ℝ) := Real.exp ((γ - d) * u)
  have hc : Continuous f := by fun_prop
  have hm : Monotone f := fun a b hab =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr hdγ))
  have hsum (k : ℕ) :
      (∑ j ∈ Finset.range k, (δ : ℝ) * f (j * (δ : ℝ))) ≤
        ∫ u in (0 : ℝ)..((k : ℝ) * (δ : ℝ)), f u := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : (k : ℝ) * (δ : ℝ) ≤ (k + 1 : ℝ) * (δ : ℝ) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) δ.coe_nonneg
      have hleft : (δ : ℝ) * f ((k : ℝ) * (δ : ℝ)) ≤
          ∫ u in ((k : ℝ) * (δ : ℝ))..((k + 1 : ℝ) * (δ : ℝ)), f u := by
        have h := intervalIntegral.integral_mono_on (μ := volume) hstep
          (intervalIntegrable_const (c := f ((k : ℝ) * (δ : ℝ))))
          (hc.intervalIntegrable _ _) (fun u hu => hm hu.1)
        rw [intervalIntegral.integral_const, smul_eq_mul, add_mul, one_mul, add_sub_cancel_left] at h
        simpa only [add_mul, one_mul] using h
      rw [Finset.sum_range_succ, Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
      exact add_le_add ih hleft
  refine (hsum n).trans ?_
  simpa only [NNReal.coe_mul, NNReal.coe_natCast] using integral_exp_noiseTime_le hdγ (n * δ)

end MatrixChaos.Noise
