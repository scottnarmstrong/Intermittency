module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Exponential integrability from square-root growth of moments. -/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace AZCondensed.Fresh.Multiplier

/-- Uniform exponential bound for a nonnegative random variable whose integer
moments grow at most as the square root of their order. -/
theorem exists_integral_exp_le_of_moment_growth (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (Y : Ω → ℝ), (∀ ω, 0 ≤ Y ω) →
        (∀ n : ℕ, 1 ≤ n → Integrable (fun ω ↦ Y ω ^ n) μ ∧
          (∫ ω, Y ω ^ n ∂μ) ^ (1 / (n : ℝ)) ≤ K * Real.sqrt n) →
        Integrable (fun ω ↦ Real.exp (Y ω)) μ ∧
          (∫ ω, Real.exp (Y ω) ∂μ) ≤ C := by
  let L := max K 0
  let A (n : ℕ) := (Real.exp 1 * L / Real.sqrt n) ^ n
  have ha (n : ℕ) : 0 ≤ A n := by dsimp [A]; positivity
  have hs : Summable A := by
    apply (summable_geometric_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
      (by norm_num)).of_norm_bounded_eventually_nat
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * Real.exp 1 * L) ^ 2 + 1)
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : 0 < (n : ℝ) := by nlinarith
    have hsq := Real.sq_sqrt hn0.le
    have hle : 2 * Real.exp 1 * L ≤ Real.sqrt n := by
      by_contra! h
      have hbad := pow_lt_pow_left₀ h (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rw [hsq] at hbad
      linarith
    rw [Real.norm_of_nonneg (ha n)]
    exact pow_le_pow_left₀ (by positivity)
      ((div_le_iff₀ (Real.sqrt_pos.2 hn0)).2 (by linarith)) n
  have hsum : 0 ≤ ∑' n, A n := tsum_nonneg ha
  refine ⟨1 + ∑' n, A n, by linarith only [hsum], ?_⟩
  intro Ω _ μ _ Y hY hm
  let F (n : ℕ) (ω : Ω) := Y ω ^ n / (n.factorial : ℝ)
  have hF (n : ℕ) : Integrable (F n) μ := by
    by_cases hn : n = 0
    · simp [hn, F]
    · exact (hm n (Nat.pos_of_ne_zero hn)).1.div_const _
  have hnF (n : ℕ) (ω : Ω) : 0 ≤ F n ω := by dsimp [F]; exact div_nonneg (pow_nonneg (hY ω) n) (by positivity)
  have hA (n : ℕ) : (∫ ω, F n ω ∂μ) ≤ A n := by
    by_cases hn : n = 0
    · simp [F, A, hn]
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hI : 0 ≤ ∫ ω, Y ω ^ n ∂μ := integral_nonneg fun ω ↦ pow_nonneg (hY ω) _
    have hb := (hm n (Nat.pos_of_ne_zero hn)).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left K 0) (Real.sqrt_nonneg _))
    have hb' := pow_le_pow_left₀ (Real.rpow_nonneg hI _) hb n
    rw [one_div, Real.rpow_inv_natCast_pow hI hn] at hb'
    change (∫ ω, Y ω ^ n / (n.factorial : ℝ) ∂μ) ≤ _
    rw [integral_div]
    refine (div_le_div_of_nonneg_right hb' (by positivity)).trans ?_
    have hf := Real.pow_div_factorial_le_exp (n : ℝ) hn0.le n
    rw [← Real.exp_one_pow] at hf
    calc
      _ = (L / Real.sqrt n) ^ n * ((n : ℝ) ^ n / n.factorial) := by
        rw [← mul_div_assoc, ← mul_pow]
        congr 2
        rw [div_mul_eq_mul_div, eq_div_iff (Real.sqrt_pos.2 hn0).ne']
        rw [mul_assoc, ← sq, Real.sq_sqrt hn0.le]
      _ ≤ (L / Real.sqrt n) ^ n * Real.exp 1 ^ n :=
        mul_le_mul_of_nonneg_left hf (by positivity)
      _ = A n := by rw [← mul_pow]; change (L / Real.sqrt n * Real.exp 1) ^ n = _; congr 1; ring
  have hFs : Summable (fun n ↦ ∫ ω, F n ω ∂μ) :=
    hs.of_nonneg_of_le (fun n ↦ integral_nonneg (hnF n)) hA
  have hmeas : AEStronglyMeasurable Y μ := by
    simpa only [pow_one] using (hm 1 le_rfl).1.aestronglyMeasurable
  have hL : (∫⁻ ω, ENNReal.ofReal (Real.exp (Y ω)) ∂μ) =
      ∑' n, ENNReal.ofReal (∫ ω, F n ω ∂μ) := by
    calc
      _ = ∫⁻ ω, ∑' n, ENNReal.ofReal (F n ω) ∂μ := by
        congr 1
        funext ω
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div,
          ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hnF n ω)
            (Real.summable_pow_div_factorial (Y ω))]
      _ = ∑' n, ∫⁻ ω, ENNReal.ofReal (F n ω) ∂μ :=
        lintegral_tsum fun n ↦ (hF n).aemeasurable.ennreal_ofReal
      _ = _ := by
        congr 1
        funext n
        exact (ofReal_integral_eq_lintegral_ofReal (hF n) (.of_forall (hnF n))).symm
  have he : Integrable (fun ω ↦ Real.exp (Y ω)) μ := by
    refine ⟨Real.continuous_exp.comp_aestronglyMeasurable hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun ω ↦ (Real.exp_pos (Y ω)).le), hL]
    exact hFs.tsum_ofReal_lt_top
  refine ⟨he, ?_⟩
  have heq : (∫ ω, Real.exp (Y ω) ∂μ) = ∑' n, ∫ ω, F n ω ∂μ := by
    calc
      _ = ∫ ω, ∑' n, F n ω ∂μ := by
        apply integral_congr_ae
        filter_upwards with ω
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      _ = _ := (integral_tsum_of_summable_integral_norm hF
        (by simpa only [Real.norm_of_nonneg, hnF] using hFs)).symm
  rw [heq]
  exact (hFs.tsum_le_tsum hA hs).trans (by linarith)

end AZCondensed.Fresh.Multiplier
