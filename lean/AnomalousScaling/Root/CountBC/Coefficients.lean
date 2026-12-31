module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import AnomalousScaling.Root.CountBC.Holder
import AnomalousScaling.Root.Moments.Weights
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Moments of the chain coefficients

The sum of absorbed terms and the transmitted product of AZ, sections/07-root.tex:443–445.
-/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace AnomalousScaling.Root

/-- The Hölder bounds for the two coefficients in the finite count iteration. -/
theorem count_chain_coefficient_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {b : ℕ} (hb : 1 ≤ b) {q A δ : ℝ} (hq : 1 ≤ q) (hA : 0 ≤ A)
    (g : ℕ → ℝ) (hg : ∀ k < b, 1 ≤ δ * g k)
    (u : ℕ → Ω → ℝ≥0∞) (hu : ∀ k < b, Measurable (u k))
    (hU : ∀ k < b, eLpNorm (u k) (ENNReal.ofReal ((b : ℝ) * q)) μ ≤
      ENNReal.ofReal (2 * Real.exp A)) :
    let r := fun k ω ↦ ENNReal.ofReal (Real.exp (-A * (δ * g k))) * u k ω
    eLpNorm (fun ω ↦ ∑ k ∈ Finset.range b, (∏ j ∈ Finset.range k, r j ω) * u k ω)
        (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (2 ^ (b + 1) * Real.exp A) ∧
      eLpNorm (fun ω ↦ ∏ j ∈ Finset.range b, r j ω) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (2 ^ b * Real.exp (-A * (δ * (∑ k ∈ Finset.range b, g k) - b))) := by
  intro r
  let Q := ENNReal.ofReal ((b : ℝ) * q)
  let U := ENNReal.ofReal (2 * Real.exp A)
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hb₀ : 0 < (b : ℝ) := by exact_mod_cast hb
  have hm k (hk : k < b) : Measurable (r k) := measurable_const.mul (hu k hk)
  have hr k (hk : k < b) : eLpNorm (r k) Q μ ≤
      ENNReal.ofReal (2 * Real.exp (-A * (δ * g k - 1))) := by
    calc
      _ = ENNReal.ofReal (Real.exp (-A * (δ * g k))) * eLpNorm (u k) Q μ :=
        rootMoment_const_mul (hu k hk) (mul_pos hb₀ hq₀) _
      _ ≤ ENNReal.ofReal (Real.exp (-A * (δ * g k))) * U := mul_le_mul' le_rfl (hU k hk)
      _ = _ := by
        dsimp only [U]
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_left_comm, ← Real.exp_add]
        congr 3
        ring
  have htwo k (hk : k < b) : eLpNorm (r k) Q μ ≤ 2 := by
    have hexp := Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA)
      (sub_nonneg.mpr (hg k hk)))
    exact (hr k hk).trans (by simpa using ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right
      (show (0 : ℝ) ≤ 2 by norm_num) hexp))
  constructor
  · let f k ω := (∏ j ∈ Finset.range k, r j ω) * u k ω
    have hnorm k (hk : k < b) :
        eLpNorm (f k) (ENNReal.ofReal q) μ ≤ (2 : ℝ≥0∞) ^ k * U := by
      let F j := if j = k then u k else r j
      have hF j (hj : j ∈ Finset.range (k + 1)) : Measurable (F j) := by
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) with hj' | rfl
        · simpa only [F, ite_eq_right hj'.ne] using hm j (hj'.trans hk)
        · simpa only [F, ite_eq_left rfl] using hu j hk
      have hff : (fun ω ↦ ∏ j ∈ Finset.range (k + 1), F j ω) = f k := by
        funext ω
        rw [Finset.prod_range_succ]
        simp only [f, F, ite_eq_left rfl]
        congr 1
        exact Finset.prod_congr rfl fun j hj ↦ by
          simp only [ite_eq_right (Finset.mem_range.mp hj).ne]
      have hQ : ENNReal.ofReal (((Finset.range (k + 1)).card : ℝ) * q) ≤ Q := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hq₀.le)
        rw [Finset.card_range]
        exact_mod_cast Nat.succ_le_of_lt hk
      rw [← hff]
      refine (count_chain_eLpNorm_prod_le (Finset.range (k + 1)) hF hq₀).trans (le_trans (b := ∏ j ∈ Finset.range (k + 1), eLpNorm (F j) Q μ) ?_ ?_)
      · exact Finset.prod_le_prod fun j _ ↦
          eLpNorm_le_eLpNorm_of_exponent_le hQ
      · rw [Finset.prod_range_succ]
        refine mul_le_mul' ?_ (by simpa only [F, ite_eq_left rfl] using hU k hk)
        calc
          _ ≤ ∏ _j ∈ Finset.range k, (2 : ℝ≥0∞) := by
            refine Finset.prod_le_prod fun j hj ↦ ?_
            have hj' := Finset.mem_range.mp hj
            simpa only [F, ite_eq_right hj'.ne] using htwo j (hj'.trans hk)
          _ = _ := by rw [Finset.prod_const, Finset.card_range]
    have hqE : 1 ≤ ENNReal.ofReal q := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
    have hsum : (∑ k ∈ Finset.range b, (2 : ℝ≥0∞) ^ k) ≤ (2 : ℝ≥0∞) ^ b := by
      clear hnorm f htwo hr hm hU hu hg hb hb₀ Q
      induction b with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, pow_succ, mul_two]
        exact add_le_add_left ih _
    calc
      _ ≤ ∑ k ∈ Finset.range b, eLpNorm (f k) (ENNReal.ofReal q) μ := by
        have hfun : (fun ω ↦ ∑ k ∈ Finset.range b, f k ω) = ∑ k ∈ Finset.range b, f k := by
          funext ω
          exact (Finset.sum_apply ω _ _).symm
        change eLpNorm (fun ω ↦ ∑ k ∈ Finset.range b, f k ω) _ μ ≤ _
        rw [hfun]
        exact eLpNorm_sum_le hqE
      _ ≤ ∑ k ∈ Finset.range b, (2 : ℝ≥0∞) ^ k * U :=
        Finset.sum_le_sum fun k hk ↦ hnorm k (Finset.mem_range.mp hk)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        refine (mul_le_mul' hsum le_rfl).trans_eq ?_
        simp only [U, ← ENNReal.ofReal_pow zero_le_two, ← ENNReal.ofReal_ofNat (n := 2),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ b), pow_succ, mul_assoc]
  · have H := count_chain_eLpNorm_prod_le (μ := μ) (Finset.range b)
      (fun j hj ↦ hm j (Finset.mem_range.mp hj)) hq₀
    rw [Finset.card_range] at H
    refine H.trans ((Finset.prod_le_prod fun j hj ↦ hr j (Finset.mem_range.mp hj)).trans_eq ?_)
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range, ← Real.exp_sum]
    congr 3
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, Finset.card_range, mul_one]

end AnomalousScaling.Root
