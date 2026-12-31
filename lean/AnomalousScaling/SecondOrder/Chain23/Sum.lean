module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import AnomalousScaling.SecondOrder.Chain23.Binomial
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith

/-!
# Summing the terms of the second-order chain step

The real exponent is split into its integer and fractional parts, and the
binomial coefficients of the low and high orders are summed as in AZ
`sections/11-second-order.tex:211-215,249-253`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

/-- Expand the integer part and use subadditivity at the fractional part. -/
theorem so_chain_binomial_expand (A R : ℝ≥0∞) {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) :
    let m := ⌊p - q⌋₊
    let r := p - q - m
    (A + R) ^ (p - q) * A ^ q ≤
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ≥0∞) *
        (A ^ (p - i) * R ^ (i : ℝ) + A ^ (p - (i + r)) * R ^ (i + r)) := by
  intro m r
  have hm : (m : ℝ) ≤ p - q := Nat.floor_le (sub_nonneg.2 hqp)
  have hmr := Nat.lt_floor_add_one (p - q)
  have hr : 0 ≤ r := by dsimp [r]; linarith only [hm]
  have hr₁ : r ≤ 1 := by dsimp [r, m]; linarith only [hmr]
  have hfrac : (A + R) ^ r ≤ A ^ r + R ^ r := ENNReal.rpow_add_le_add_rpow _ _ hr hr₁
  calc
    _ = (R + A) ^ m * ((A + R) ^ r * A ^ q) := by
      rw [show p - q = (m : ℝ) + r by dsimp [r]; ring,
        ENNReal.rpow_add_of_nonneg _ _ (Nat.cast_nonneg _) hr, ENNReal.rpow_natCast,
        mul_assoc, add_comm A R]
    _ ≤ (R + A) ^ m * ((A ^ r + R ^ r) * A ^ q) :=
      mul_le_mul' le_rfl (mul_le_mul' hfrac le_rfl)
    _ = _ := by
      rw [add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hcast : ((m - i : ℕ) : ℝ) = (m : ℝ) - i := Nat.cast_sub him
      have hsub : 0 ≤ (m : ℝ) - i := sub_nonneg.mpr (Nat.cast_le.mpr him)
      rw [← ENNReal.rpow_natCast R i, ← ENNReal.rpow_natCast A (m - i), hcast, add_mul, mul_add]
      have h₁ : A ^ ((m : ℝ) - i) * A ^ r * A ^ q = A ^ (p - i) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hsub hr,
          ← ENNReal.rpow_add_of_nonneg _ _ (add_nonneg hsub hr) hq]
        congr 1
        dsimp [r]
        ring
      have h₂ : A ^ ((m : ℝ) - i) * A ^ q = A ^ (p - (i + r)) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hsub hq]
        congr 1
        dsimp [r]
        ring
      rw [show R ^ (i + r) = R ^ (i : ℝ) * R ^ r from
        ENNReal.rpow_add_of_nonneg _ _ (Nat.cast_nonneg _) hr, ← h₁, ← h₂, mul_add]
      congr 1 <;> ac_rfl

/-- The two fractional-binomial families of low and high coefficients have total at most five (for every `p ≥ 1`). -/
theorem so_chain_binomial_sum_of_one_le {p q C C' γ : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hqp : q ≤ p)
    (hC : 0 ≤ C) (hC' : 0 ≤ C') (hγ : 0 ≤ γ)
    (hsmall : C * Real.sqrt (2 * p * γ) ≤ 1) (hexp : 4 * Real.exp 1 * C * p * Real.sqrt γ ≤ 1)
    (hlarge : 128 * C' * Real.sqrt (p * γ) ≤ 1) :
    let m := ⌊p - q⌋₊
    let r := p - q - m
    let w (u : ℝ) :=
      if u ≤ p / 2 then (C * Real.sqrt (max (2 * u) 1 * γ)) ^ u
      else (2 * C' * Real.sqrt (p * γ)) ^ u
    (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (w i + w (i + r))) ≤ 5 := by
  intro m r w
  have hm : (m : ℝ) ≤ p - q := Nat.floor_le (sub_nonneg.2 hqp)
  have hm₁ : (m : ℝ) + 1 ≤ p := by linarith only [hm, hq]
  have hmr := Nat.lt_floor_add_one (p - q)
  have hr : 0 ≤ r := by dsimp [r]; linarith only [hm]
  have hr₁ : r < 1 := by dsimp [r, m]; linarith only [hmr]
  let B : ℝ := 2 ^ p * (2 * C' * Real.sqrt (p * γ)) ^ (p / 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hw (i : ℕ) {u : ℝ} (hu₁ : i ≤ u) (hu₂ : u < i + 1) :
      (m.choose i : ℝ) * w u ≤ (1 / 2 : ℝ) ^ i + B := by
    by_cases h : u ≤ p / 2
    · have hlow := so_chain_low_binomial_of_one_le (m := m) (i := i)
        (show (m : ℝ) ≤ p by linarith only [hm₁]) hu₁ hu₂ h hC hγ hp hsmall hexp
      exact (by simpa only [w, ite_eq_left h] using hlow : _ ≤ (1 / 2 : ℝ) ^ i).trans (le_add_of_nonneg_right hB)
    · have hbase : 2 * C' * Real.sqrt (p * γ) ≤ 1 := by linarith only [hlarge]
      have hbase₀ : 0 ≤ 2 * C' * Real.sqrt (p * γ) := by positivity
      have hchoose : (m.choose i : ℝ) ≤ (2 : ℝ) ^ p := by
        calc
          _ ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.choose_le_two_pow m i
          _ ≤ _ := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hm₁])
      refine (show (m.choose i : ℝ) * w u ≤ B by
        rw [show w u = _ from ite_eq_right h]
        exact mul_le_mul hchoose (Real.rpow_le_rpow_of_exponent_ge' hbase₀ hbase
          (by linarith only [hp]) (le_of_not_ge h)) (Real.rpow_nonneg hbase₀ _) (by positivity)).trans
        (le_add_of_nonneg_left (by positivity))
  have hg : (∑ i ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ i) ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have h := pow_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) (m + 1)
    norm_num
    linarith only [h]
  have hh : 2 * p * B ≤ 1 := by
    have H := so_chain_high_binomial_of_one_le hp hC' hlarge
    simpa only [B, ← mul_assoc] using H
  calc
    _ ≤ ∑ i ∈ Finset.range (m + 1), (((1 / 2 : ℝ) ^ i + B) + ((1 / 2 : ℝ) ^ i + B)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_add]
      exact add_le_add (hw i le_rfl (by linarith)) (hw i (by linarith only [hr]) (by linarith only [hr₁]))
    _ = 2 * (∑ i ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ i) + 2 * ((m : ℝ) + 1) * B := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (show 2 * ((m : ℝ) + 1) ≤ 2 * p by linarith) hB
      linarith only [hg, hh, h]

/-- The two fractional-binomial families of low and high coefficients have total at most five. -/
theorem so_chain_binomial_sum_le {p q C C' γ : ℝ} (hp : 2 ≤ p) (hq : 1 ≤ q) (hqp : q ≤ p)
    (hC : 0 ≤ C) (hC' : 0 ≤ C') (hγ : 0 ≤ γ)
    (hsmall : C * Real.sqrt (2 * p * γ) ≤ 1) (hexp : 4 * Real.exp 1 * C * p * Real.sqrt γ ≤ 1)
    (hlarge : 128 * C' * Real.sqrt (p * γ) ≤ 1) :
    let m := ⌊p - q⌋₊
    let r := p - q - m
    let w (u : ℝ) :=
      if u ≤ p / 2 then (C * Real.sqrt (max (2 * u) 1 * γ)) ^ u
      else (2 * C' * Real.sqrt (p * γ)) ^ u
    (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (w i + w (i + r))) ≤ 5 :=
  so_chain_binomial_sum_of_one_le (one_le_two.trans hp) hq hqp hC hC' hγ hsmall hexp hlarge

/-- The sum of the low and high moment estimates bounds the second term of (e.so.two) (for every `p ≥ 1`). -/
theorem so_lintegral_chain_binomial_of_one_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X A R : Ω → ℝ≥0∞}
    (hX : AEMeasurable X μ) (hA : AEMeasurable A μ) (hR : AEMeasurable R μ)
    {p q C C' γ : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hqp : q ≤ p)
    (hC : 0 ≤ C) (hC' : 0 ≤ C') (hγ : 0 ≤ γ)
    (hsmall : C * Real.sqrt (2 * p * γ) ≤ 1) (hexp : 4 * Real.exp 1 * C * p * Real.sqrt γ ≤ 1)
    (hlarge : 128 * C' * Real.sqrt (p * γ) ≤ 1) {P : ℝ≥0∞}
    (hterm : ∀ u ∈ Set.Icc (0 : ℝ) (p - q), (∫⁻ ω, X ω * (A ω ^ (p - u) * R ω ^ u) ∂μ) ≤
      P * ENNReal.ofReal (if u ≤ p / 2 then (C * Real.sqrt (max (2 * u) 1 * γ)) ^ u
        else (2 * C' * Real.sqrt (p * γ)) ^ u)) :
    (∫⁻ ω, X ω * ((A ω + R ω) ^ (p - q) * A ω ^ q) ∂μ) ≤ 5 * P := by
  let m := ⌊p - q⌋₊
  let r := p - q - m
  let w (u : ℝ) :=
    if u ≤ p / 2 then (C * Real.sqrt (max (2 * u) 1 * γ)) ^ u
    else (2 * C' * Real.sqrt (p * γ)) ^ u
  let f (u : ℝ) (ω : Ω) := X ω * (A ω ^ (p - u) * R ω ^ u)
  have hf (u : ℝ) : AEMeasurable (f u) μ := hX.mul ((hA.pow_const _).mul (hR.pow_const _))
  have hm : (m : ℝ) ≤ p - q := Nat.floor_le (sub_nonneg.2 hqp)
  have hr : 0 ≤ r := sub_nonneg.2 hm
  have hw (u : ℝ) : 0 ≤ w u := by dsimp only [w]; split <;> positivity
  calc
    _ ≤ ∫⁻ ω, ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ≥0∞) * (f i ω + f (i + r) ω) ∂μ := by
      refine lintegral_mono fun ω ↦ ?_
      refine (mul_le_mul' (le_refl (X ω)) (so_chain_binomial_expand (A ω) (R ω)
        (zero_le_one.trans hq) hqp)).trans_eq ?_
      dsimp only [f, m, r]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_add, mul_left_comm]
    _ ≤ ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ≥0∞) * (P * ENNReal.ofReal (w i) + P * ENNReal.ofReal (w (i + r))) := by
      have hmeas (i : ℕ) : AEMeasurable (fun ω ↦ (m.choose i : ℝ≥0∞) * (f i ω + f (i + r) ω)) μ :=
        ((hf i).add (hf (i + r))).const_mul _
      rw [lintegral_finsetSum' _ fun i _ ↦ hmeas i]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have him : (i : ℝ) ≤ m := Nat.cast_le.2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      have hi₀ : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      have h₁ := hterm i ⟨hi₀, him.trans hm⟩
      have h₂ := hterm (i + r) ⟨add_nonneg hi₀ hr, by dsimp [r]; linarith only [him]⟩
      rw [lintegral_const_mul'' _ (f := fun ω ↦ f i ω + f (i + r) ω) ((hf i).add (hf (i + r))),
        lintegral_add_left' (hf i)]
      exact mul_le_mul' le_rfl (add_le_add h₁ h₂)
    _ = P * ENNReal.ofReal (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (w i + w (i + r))) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (add_nonneg (hw _) (hw _))),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_add (hw _) (hw _), ← mul_add, mul_left_comm]
    _ ≤ _ := by
      rw [mul_comm (5 : ℝ≥0∞), ← ENNReal.ofReal_ofNat]
      exact mul_le_mul' le_rfl
        (ENNReal.ofReal_le_ofReal (so_chain_binomial_sum_of_one_le hp hq hqp hC hC' hγ hsmall hexp hlarge))

/-- The sum of the low and high moment estimates bounds the second term of (e.so.two). -/
theorem so_lintegral_chain_binomial_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X A R : Ω → ℝ≥0∞}
    (hX : AEMeasurable X μ) (hA : AEMeasurable A μ) (hR : AEMeasurable R μ)
    {p q C C' γ : ℝ} (hp : 2 ≤ p) (hq : 1 ≤ q) (hqp : q ≤ p)
    (hC : 0 ≤ C) (hC' : 0 ≤ C') (hγ : 0 ≤ γ)
    (hsmall : C * Real.sqrt (2 * p * γ) ≤ 1) (hexp : 4 * Real.exp 1 * C * p * Real.sqrt γ ≤ 1)
    (hlarge : 128 * C' * Real.sqrt (p * γ) ≤ 1) {P : ℝ≥0∞}
    (hterm : ∀ u ∈ Set.Icc (0 : ℝ) (p - q), (∫⁻ ω, X ω * (A ω ^ (p - u) * R ω ^ u) ∂μ) ≤
      P * ENNReal.ofReal (if u ≤ p / 2 then (C * Real.sqrt (max (2 * u) 1 * γ)) ^ u
        else (2 * C' * Real.sqrt (p * γ)) ^ u)) :
    (∫⁻ ω, X ω * ((A ω + R ω) ^ (p - q) * A ω ^ q) ∂μ) ≤ 5 * P :=
  so_lintegral_chain_binomial_of_one_le hX hA hR (one_le_two.trans hp) hq hqp hC hC' hγ hsmall hexp hlarge hterm

end AnomalousScaling.SecondOrder
