module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import AnomalousScaling.Prelim.HomogModel.ErrorBounds

/-! # The cell aggregation

Use one common deviation for all truncated layers, and bound the whole
remaining weighted series by its first moment.
-/

public section

open MeasureTheory
open Filter
open scoped ENNReal

namespace QuenchedIntermittency

/-- Combine the truncated-layer event and the first moment of the remainder.
All weights, including the unweighted initial layer, are included in the
two scalar mass bounds. -/
theorem cell_aggregation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {C B a γ K D p : ℝ} (hC : 0 < C) (hB : 0 ≤ B) (ha : 0 < a) (hγ : 0 < γ) (hK : 0 < K)
    (hD : 0 ≤ D) (hDsmall : D ≤ K ^ 2 / 4) (hp : 0 ≤ p)
    (hγsmall : γ ≤ (((a / 2)⁻¹ + B + 1)⁻¹) ^ 3)
    (X : Ω → ℝ) (Y : ℕ → Ω → ℝ) (R : ℕ → Ω → ℝ≥0∞)
    (w t : ℕ → ℝ≥0∞) (hw : ∑' i, w i ≤ 2) (ht : ∑' i, t i ≤ ENNReal.ofReal D)
    (hR : ∀ i, Measurable (R i) ∧ ∫⁻ ω, R i ω ∂μ ≤ ENNReal.ofReal (B * Real.exp (-(a / γ))))
    (hY : μ (⋃ i, {ω | K ^ 2 / (8 * C) < Y i ω}) ≤ ENNReal.ofReal p)
    (hX : ∀ᵐ ω ∂μ, ENNReal.ofReal (X ω ^ 2) ≤ ∑' i,
      (w i * ENNReal.ofReal (C * γ * Y i ω) + t i * (ENNReal.ofReal γ + R i ω))) :
    μ {ω | K * Real.sqrt γ < X ω} ≤
      ENNReal.ofReal (p + 2 * Real.exp (-((a / 2) / γ))) := by
  let S := ⋃ i, {ω | K ^ 2 / (8 * C) < Y i ω}
  let U (ω : Ω) := ∑' i, t i * R i ω
  let v := K ^ 2 * γ / 2
  have hv : 0 < v := by dsimp only [v]; positivity
  have hum : Measurable U := Measurable.tsum fun i ↦ measurable_const.mul (hR i).1
  have humom : ∫⁻ ω, U ω ∂μ ≤ ENNReal.ofReal (D * (B * Real.exp (-(a / γ)))) := by
    dsimp only [U]
    have hm (i : ℕ) : Measurable (fun ω ↦ t i * R i ω) := measurable_const.mul (hR i).1
    rw [lintegral_tsum (fun i ↦ (hm i).aemeasurable)]
    have hi (i : ℕ) : (∫⁻ ω, t i * R i ω ∂μ) = t i * ∫⁻ ω, R i ω ∂μ :=
      lintegral_const_mul (t i) (hR i).1
    simp_rw [hi]
    refine (ENNReal.tsum_le_tsum (fun i ↦ mul_le_mul_right (hR i).2 (t i))).trans ?_
    rw [ENNReal.tsum_mul_right, ENNReal.ofReal_mul hD]
    exact mul_le_mul_left ht _
  have hCover : {ω | K * Real.sqrt γ < X ω} ≤ᵐ[μ] S ∪ {ω | ENNReal.ofReal v ≤ U ω} := by
    filter_upwards [hX] with ω hω hx
    by_contra hno
    have hYn (i : ℕ) : Y i ω ≤ K ^ 2 / (8 * C) := by
      exact le_of_not_gt fun hi ↦ hno (Or.inl (Set.mem_iUnion.2 ⟨i, hi⟩))
    have hU : U ω ≤ ENNReal.ofReal v :=
      le_of_lt (lt_of_not_ge (fun hu ↦ hno (Or.inr hu)))
    have hCγ : 0 ≤ C * γ := mul_nonneg hC.le hγ.le
    have hmass (i : ℕ) : ENNReal.ofReal (C * γ * Y i ω) ≤ ENNReal.ofReal (K ^ 2 * γ / 8) := by
      apply ENNReal.ofReal_le_ofReal
      exact (mul_le_mul_of_nonneg_left (hYn i) hCγ).trans_eq (by field_simp)
    have hsmall : (∑' i, w i * ENNReal.ofReal (C * γ * Y i ω)) ≤ ENNReal.ofReal (K ^ 2 * γ / 4) := by
      refine (ENNReal.tsum_le_tsum fun i ↦ mul_le_mul_right (hmass i) (w i)).trans ?_
      rw [ENNReal.tsum_mul_right]
      refine (mul_le_mul_left hw _).trans_eq ?_
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    have hdet : (∑' i, t i * ENNReal.ofReal γ) ≤ ENNReal.ofReal (K ^ 2 * γ / 4) := by
      rw [ENNReal.tsum_mul_right, show K ^ 2 * γ / 4 = K ^ 2 / 4 * γ by ring,
        ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_left (ht.trans (ENNReal.ofReal_le_ofReal hDsmall)) _
    simp_rw [mul_add, ← add_assoc, ENNReal.tsum_add] at hω
    have hsum := hω.trans (add_le_add (add_le_add hsmall hdet) hU)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) hv.le] at hsum
    have he : K ^ 2 * γ / 4 + K ^ 2 * γ / 4 + v = K ^ 2 * γ := by dsimp only [v]; ring
    rw [he] at hsum
    have hx₀ : 0 ≤ K * Real.sqrt γ := by positivity
    have hx₂ := pow_lt_pow_left₀ (show K * Real.sqrt γ < X ω from hx) hx₀ (by decide : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt hγ.le] at hx₂
    exact (not_lt_of_ge hsum) (ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨hx₂, lt_of_le_of_lt (by positivity) hx₂⟩)
  have hMarkov := meas_ge_le_lintegral_div (μ := μ) hum.aemeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hv) ENNReal.ofReal_ne_top
  have hrare : μ {ω | ENNReal.ofReal v ≤ U ω} ≤ ENNReal.ofReal (2 * Real.exp (-((a / 2) / γ))) := by
    refine hMarkov.trans ((ENNReal.div_le_div_right humom _).trans ?_)
    rw [← ENNReal.ofReal_div_of_pos hv]
    apply ENNReal.ofReal_le_ofReal
    have hD' : D * (B * Real.exp (-(a / γ))) / v ≤ B / (2 * γ) * Real.exp (-(a / γ)) := by
      apply (div_le_iff₀ hv).2
      have hh := mul_le_mul_of_nonneg_right hDsmall (mul_nonneg hB (Real.exp_pos (-(a / γ))).le)
      refine hh.trans_eq ?_
      dsimp only [v]
      field_simp
      ring
    refine hD'.trans ?_
    let c := a / 2
    have hc : 0 < c := by dsimp only [c]; positivity
    have hexp : Real.exp (-(a / γ)) = Real.exp (-(c / γ)) * Real.exp (-(c / γ)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [c]
      ring
    have haux := AnomalousScaling.Prelim.homog_exp_neg_inv_le hc hγ 2
    have hcg : (c⁻¹ * γ)^2 = c⁻¹ ^ 2 * γ ^ 2 := mul_pow _ _ _
    norm_num only [Nat.factorial, Nat.reduceMul, Nat.cast_ofNat, Nat.cast_one, mul_one, ← div_eq_mul_inv] at haux
    rw [hcg] at haux
    have hBγ : B * c⁻¹ ^ 2 * γ ≤ 1 := by
      let F := c⁻¹ + B + 1
      have hB' : B * c⁻¹ ^ 2 * γ ≤ 1 := by
        calc
          _ ≤ F * F ^ 2 * (F⁻¹) ^ 3 := by
            have hi : B ≤ F := by dsimp only [F]; linarith only [inv_pos.2 hc]
            have hj : c⁻¹ ^ 2 ≤ F ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 hc.le)
              (by dsimp only [F]; linarith only [hB]) _
            have hFγ : γ ≤ F⁻¹ ^ 3 := by
              exact hγsmall
            exact mul_le_mul (mul_le_mul hi hj (sq_nonneg _) (by positivity))
              hFγ hγ.le (by positivity)
          _ ≤ _ := by
            have hn : F ≠ 0 := by positivity
            field_simp
            linarith
      exact hB'
    rw [hexp, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have hbdiv : 0 ≤ B / (2 * γ) := by positivity
    refine (mul_le_mul_of_nonneg_left haux hbdiv).trans ?_
    calc
      _ = B * c⁻¹ ^ 2 * γ := by field_simp
      _ ≤ 2 := hBγ.trans (by norm_num)
  exact (measure_mono_ae hCover).trans ((measure_union_le _ _).trans
    ((add_le_add hY hrare).trans_eq (ENNReal.ofReal_add hp (by positivity)).symm))

end QuenchedIntermittency
