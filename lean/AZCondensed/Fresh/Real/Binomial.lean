module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Uniform real moments from finitely many integer moments

The binomial expansion at the ceiling exponent is majorized by a summable
series whose coefficients depend only on the moment constant.

Adapted from `AnomalousScaling/SecondOrder/Chain23/Binomial.lean` (the factorial estimate).
-/

public section

open MeasureTheory Filter Finset
open scoped BigOperators

namespace AZCondensed.Fresh.RealMoment

private theorem summable_sqrt_denominator_pow (K : ℝ) (hK : 0 ≤ K) :
    Summable (fun j : ℕ => (K / Real.sqrt j) ^ j) := by
  apply (summable_geometric_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (by norm_num)).of_norm_bounded_eventually_nat
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * K) ^ 2 + 1)
  refine eventually_atTop.mpr ⟨N, fun j hj => ?_⟩
  have hj' : (N : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : 0 < (j : ℝ) := by nlinarith
  have hsq := Real.sq_sqrt hj0.le
  have hs : 0 < Real.sqrt j := Real.sqrt_pos.2 hj0
  have hle : 2 * K ≤ Real.sqrt j := by
    by_contra! h
    nlinarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hs).2 (by linarith)) j

private theorem choose_mul_moment_bound {p K : ℝ} (hp : 0 < p) (hK : 0 ≤ K)
    {n j : ℕ} (hn : (n : ℝ) ≤ 4 * p) (hj : 0 < j) :
    (n.choose j : ℝ) * (K * Real.sqrt j / p) ^ j ≤
      (4 * Real.exp 1 * K / Real.sqrt j) ^ j := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hsqrt : 0 < Real.sqrt j := Real.sqrt_pos.2 hj0
  have hchoose : (n.choose j : ℝ) ≤ (4 * p) ^ j / (j.factorial : ℝ) :=
    (Nat.choose_le_pow_div j n).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hn _) (by positivity))
  have hfac := Real.pow_div_factorial_le_exp (j : ℝ) hj0.le j
  rw [← Real.exp_one_pow] at hfac
  calc
    _ ≤ ((4 * p) ^ j / (j.factorial : ℝ)) * (K * Real.sqrt j / p) ^ j := by
      gcongr
    _ = (4 * K * Real.sqrt j) ^ j / (j.factorial : ℝ) := by
      rw [div_mul_eq_mul_div, ← mul_pow]
      congr 1
      field_simp
    _ = (4 * K / Real.sqrt j) ^ j * ((j : ℝ) ^ j / j.factorial) := by
      rw [← mul_div_assoc, ← mul_pow]
      have heq : 4 * K * Real.sqrt j = 4 * K / Real.sqrt j * (j : ℝ) := by
        rw [div_mul_eq_mul_div, eq_div_iff hsqrt.ne']
        rw [mul_assoc, ← sq, Real.sq_sqrt hj0.le]
      rw [heq]
    _ ≤ (4 * K / Real.sqrt j) ^ j * Real.exp 1 ^ j :=
      mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; ring

/-- Equation (4.30). Uniform real moment of order `3*p`, under integer moment bounds up to its
ceiling. A finite moment is represented with integrability and its usual real moment root. -/
theorem exists_integral_one_add_abs_rpow_le (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (p : ℝ) (_hp : 2 ≤ p) (Z : Ω → ℝ),
        (∀ q : ℕ, 1 ≤ q → q ≤ ⌈3 * p⌉₊ →
          Integrable (fun ω => |Z ω| ^ q) μ ∧
            (∫ ω, |Z ω| ^ q ∂μ) ^ (1 / (q : ℝ)) ≤ K * Real.sqrt q / p) →
        Integrable (fun ω => (1 + |Z ω|) ^ (3 * p)) μ ∧
          (∫ ω, (1 + |Z ω|) ^ (3 * p) ∂μ) ≤ C := by
  let L := max K 0
  have hL : 0 ≤ L := le_max_right _ _
  let a (j : ℕ) := (4 * Real.exp 1 * L / Real.sqrt j) ^ j
  have ha : ∀ j, 0 ≤ a j := fun j => by dsimp [a]; positivity
  have hs : Summable a := summable_sqrt_denominator_pow _ (by positivity)
  have hsum : 0 ≤ ∑' j, a j := tsum_nonneg ha
  refine ⟨1 + ∑' j, a j, by linarith, ?_⟩
  intro Ω _ μ _ p hp Z hmom
  have hp0 : 0 < p := by linarith
  let n := ⌈3 * p⌉₊
  have hn : (n : ℝ) ≤ 4 * p := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * p)).le.trans (by linarith)
  have hn1 : 1 ≤ n := Nat.one_le_ceil_iff.mpr (by positivity)
  have hmeas : AEStronglyMeasurable (fun ω => |Z ω|) μ := by
    simpa only [pow_one] using (hmom 1 le_rfl hn1).1.aestronglyMeasurable
  have hi (j : ℕ) (hj : j ∈ range (n + 1)) :
      Integrable (fun ω => |Z ω| ^ j * (n.choose j : ℝ)) μ := by
    by_cases hj0 : j = 0
    · simp [hj0]
    · exact (hmom j (by omega) (by simpa using Nat.lt_succ_iff.mp (mem_range.mp hj))).1.mul_const _
  have hexpand (ω : Ω) : (1 + |Z ω|) ^ n =
      ∑ j ∈ range (n + 1), |Z ω| ^ j * (n.choose j : ℝ) := by
    rw [add_comm, add_pow]
    simp
  have hnint : Integrable (fun ω => (1 + |Z ω|) ^ n) μ := by
    simp_rw [hexpand]
    exact integrable_finsetSum _ hi
  have hle (ω : Ω) : (1 + |Z ω|) ^ (3 * p) ≤ (1 + |Z ω|) ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg _)) (Nat.le_ceil _)
  have htarget : Integrable (fun ω => (1 + |Z ω|) ^ (3 * p)) μ :=
    hnint.mono_nonneg
      ((Real.continuous_rpow_const (by positivity : 0 ≤ 3 * p)).comp_aestronglyMeasurable
        (aestronglyMeasurable_const.add hmeas))
      (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall hle)
  refine ⟨htarget, (integral_mono htarget hnint hle).trans ?_⟩
  simp_rw [hexpand]
  rw [integral_finsetSum _ hi]
  refine (sum_le_sum fun j hj => ?_).trans ((hs.sum_le_tsum _ (fun j _ => ha j)).trans (by linarith))
  rw [integral_mul_const]
  by_cases hj0 : j = 0
  · simp [hj0, a]
  have hjp : 0 < j := Nat.pos_of_ne_zero hj0
  have hbound := (hmom j hjp (Nat.lt_succ_iff.mp (mem_range.mp hj))).2
  have hnonneg : 0 ≤ ∫ ω, |Z ω| ^ j ∂μ := integral_nonneg fun _ => by positivity
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hnonneg _) (hbound.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left K 0) (by positivity)) hp0.le)) j
  rw [one_div, Real.rpow_inv_natCast_pow hnonneg hj0] at hpow
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans (choose_mul_moment_bound hp0 hL hn hjp)

end AZCondensed.Fresh.RealMoment
