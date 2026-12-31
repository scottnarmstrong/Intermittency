module

public import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.OuterMeasure.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Summing the descendant-layer probabilities

At a fixed normalized deviation the exponent grows at least geometrically
with the depth. The bound retains the exponent of the first layer.
-/

public section

open MeasureTheory

namespace QuenchedIntermittency

/-- A union over deeper layers costs only the geometric prefactor 2. -/
theorem layer_union (d L : ℕ) (hd : 1 ≤ d) {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : ℕ → Set α) {A b : ℝ} (hA : 0 ≤ A) (hb : Real.log 2 ≤ b)
    (hS : ∀ i, μ (S i) ≤ ENNReal.ofReal (A * Real.exp (-(b * (3 : ℝ) ^ (d * (i + L)))))) :
    μ (⋃ i, S i) ≤ ENNReal.ofReal (2 * A * Real.exp (-(b * (3 : ℝ) ^ (d * L)))) := by
  let x := b * (3 : ℝ) ^ (d * L)
  have hx : Real.log 2 ≤ x := by
    have hb₀ : 0 ≤ b := (Real.log_nonneg (by norm_num)).trans hb
    exact hb.trans (le_mul_of_one_le_right hb₀ (one_le_pow₀ (by norm_num)))
  have hx₀ : 0 ≤ x := (Real.log_nonneg (by norm_num)).trans hx
  have hpow (i : ℕ) : (1 + (i : ℝ)) ≤ (3 : ℝ) ^ (d * i) := by
    calc
      _ ≤ (3 : ℝ) ^ i := by
        induction i with
        | zero => norm_num
        | succ i hi =>
          rw [Nat.cast_succ, pow_succ]
          linarith only [hi, (show (0 : ℝ) ≤ i by positivity)]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by simpa only [one_mul] using Nat.mul_le_mul_right i hd)
  have hterm (i : ℕ) : μ (S i) ≤ ENNReal.ofReal (A * Real.exp (-x) * (1 / 2 : ℝ) ^ i) := by
    refine (hS i).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Nat.mul_add, pow_add]
    change A * Real.exp (-(b * ((3 : ℝ) ^ (d * i) * (3 : ℝ) ^ (d * L)))) ≤ _
    have hsplit : b * ((3 : ℝ) ^ (d * i) * (3 : ℝ) ^ (d * L)) = x * (3 : ℝ) ^ (d * i) := by
      dsimp only [x]
      ring
    rw [hsplit, mul_assoc A]
    apply mul_le_mul_of_nonneg_left _ hA
    have hcomp : x + Real.log 2 * i ≤ x * (3 : ℝ) ^ (d * i) := by
      linarith only [mul_le_mul_of_nonneg_left (hpow i) hx₀,
        mul_le_mul_of_nonneg_right hx (show (0 : ℝ) ≤ i by positivity)]
    calc
      _ ≤ Real.exp (-(x + Real.log 2 * i)) := Real.exp_le_exp.mpr (neg_le_neg hcomp)
      _ = _ := by
        rw [neg_add, Real.exp_add, show -(Real.log 2 * i) = (i : ℝ) * -Real.log 2 by ring,
          Real.exp_nat_mul, Real.exp_neg (Real.log 2), Real.exp_log (by norm_num)]
        norm_num
  refine (measure_iUnion_le S).trans ((ENNReal.tsum_le_tsum hterm).trans_eq ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (A * Real.exp (-x))),
    tsum_mul_left, tsum_geometric_two]
  congr 1
  ring

end QuenchedIntermittency
