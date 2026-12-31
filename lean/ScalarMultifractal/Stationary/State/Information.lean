module

public import ScalarMultifractal.Stationary.State.Address
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.Martingale.Convergence

/-! # Information along an address (Section 10b.1, Step (M))

Source: `sections/10b-heights.tex:24`. For a law `p` on the addresses and `p`-almost every `α`, the
information `-log₃ p([α|n])` and the sum of the entropies `H₃` of the conditional digit laws differ by
`o(n)`: the differences `Z_j` of the summands are orthogonal and bounded in `L²`, so
`∑ Z_j / (j + 1)` converges as an `L²`-bounded martingale, and Kronecker's lemma applies. -/

public section

open MeasureTheory Set PiNat Filter Topology
open scoped ENNReal NNReal

namespace ScalarMultifractal.Stationary

variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
  [BorelSpace A]

/-- The entropy `H₃` of the law of the first digit. -/
@[expose] noncomputable def digitEntropy (p : AddressLaw A) : ℝ :=
  -∑ i, digitProb p i * Real.logb 3 (digitProb p i)

/-- Kronecker's lemma for the weights `j + 1`. -/
private theorem tendsto_average_of_tendsto_sum_div {a : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, a j / (j + 1)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, a j) atTop (𝓝 0) := by
  set b : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n, a j / (j + 1) with hb
  have key (n : ℕ) : ∑ j ∈ Finset.range n, a j = n * b n - ∑ j ∈ Finset.range n, b j := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : b (n + 1) = b n + a n / (n + 1) := Finset.sum_range_succ _ _
      have h2 : ((n : ℝ) + 1) * (a n / (n + 1)) = a n := mul_div_cancel₀ _ (by positivity)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, h1]
      push_cast
      linear_combination -h2
  have h' := h.sub h.cesaro
  rw [sub_self] at h'
  refine h'.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
  simp only [key, mul_sub]
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hn)]

private theorem mul_logb_sq_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : z * Real.logb 3 z ^ 2 ≤ 4 := by
  rcases h0.eq_or_lt with rfl | hz
  · simp
  have h := Real.abs_log_mul_self_lt (√z) (Real.sqrt_pos.2 hz) (Real.sqrt_le_one.2 h1)
  have h2 : (Real.log √z * √z) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) h.le
  rw [mul_pow, Real.sq_sqrt h0, Real.log_sqrt h0, div_pow] at h2
  have h3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact Real.exp_one_lt_three.le
  rw [Real.logb, div_pow, ← mul_div_assoc]
  refine (div_le_self (by positivity) (one_le_pow₀ h3)).trans ?_
  linarith

private theorem sum_centred {ι : Type*} (s : Finset ι) (w L : ι → ℝ) (hw : ∑ i ∈ s, w i = 1) (c : ℝ) :
    ∑ i ∈ s, w i * (c * (-L i - -∑ j ∈ s, w j * L j)) = 0 := by
  have h (i : ι) : w i * (c * (-L i - -∑ j ∈ s, w j * L j)) =
      c * (w i * ∑ j ∈ s, w j * L j) - c * (w i * L i) := by ring
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hw, one_mul, sub_self]

private theorem sum_centred_sq_le {ι : Type*} (s : Finset ι) (w L : ι → ℝ) (hw : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * (-L i - -∑ j ∈ s, w j * L j) ^ 2 ≤ ∑ i ∈ s, w i * L i ^ 2 := by
  set H := ∑ j ∈ s, w j * L j with hH
  have h (i : ι) : w i * (-L i - -H) ^ 2 = w i * L i ^ 2 - 2 * H * (w i * L i) + w i * H ^ 2 := by ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hw, ← hH]
  nlinarith only [sq_nonneg H]

variable [Nonempty A]

/-- The centred information of the digit `α_n`. -/
private noncomputable def centred (p : AddressLaw A) (α : ℕ → A) (n : ℕ) : ℝ :=
  -Real.logb 3 (digitProb (condLaw p α n) (α n)) - digitEntropy (condLaw p α n)

omit [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
private theorem centred_dependsOn (p : AddressLaw A) (n : ℕ) :
    DependsOn (fun α ↦ centred p α n) (Iio (n + 1)) := fun α β h ↦ by
  change centred p α n = centred p β n
  rw [centred, centred, h n (Nat.lt_succ_self n), show condLaw p α n = condLaw p β n from
    condLaw_dependsOn p n fun i hi ↦ h i (Nat.lt_succ_of_lt hi)]

private theorem integral_mul_centred (p : AddressLaw A) {n : ℕ} {f : (ℕ → A) → ℝ}
    (hf : DependsOn f (Iio n)) : ∫ α, f α * centred p α n ∂(p : Measure (ℕ → A)) = 0 := by
  refine (integral_digit p (h := fun α i ↦ f α * (-Real.logb 3 (digitProb (condLaw p α n) i) -
    digitEntropy (condLaw p α n))) fun i α β h ↦ ?_).trans ?_
  · change f α * _ = f β * _
    rw [hf h, show condLaw p α n = condLaw p β n from condLaw_dependsOn p n h]
  · exact integral_eq_zero_of_ae (.of_forall fun α ↦ sum_centred _ _ _ (sum_digitProb (condLaw p α n)) _)

private theorem integral_centred_sq_le (p : AddressLaw A) (n : ℕ) :
    ∫ α, centred p α n ^ 2 ∂(p : Measure (ℕ → A)) ≤ 4 * Fintype.card A := by
  have hint : DependsOn (fun α ↦ ∑ i, digitProb (condLaw p α n) i * (-Real.logb 3 (digitProb (condLaw p α n) i) -
      digitEntropy (condLaw p α n)) ^ 2) (Iio n) := fun α β h ↦
    congrArg (fun q : AddressLaw A ↦ ∑ i, digitProb q i * (-Real.logb 3 (digitProb q i) - digitEntropy q) ^ 2)
      (condLaw_dependsOn p n h)
  refine (integral_digit p (h := fun α i ↦ (-Real.logb 3 (digitProb (condLaw p α n) i) -
    digitEntropy (condLaw p α n)) ^ 2) fun i α β h ↦ ?_).trans_le ?_
  · exact congrArg (fun q : AddressLaw A ↦ (-Real.logb 3 (digitProb q i) - digitEntropy q) ^ 2)
      (condLaw_dependsOn p n h)
  · refine (integral_mono (integrable_of_dependsOn p hint) (integrable_const (4 * (Fintype.card A : ℝ)))
      fun α ↦ ?_).trans_eq (by simp)
    refine (sum_centred_sq_le _ _ _ (sum_digitProb (condLaw p α n))).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 4 fun i _ ↦
      mul_logb_sq_le (digitProb_nonneg _ _) (digitProb_le_one _ _)).trans_eq ?_
    rw [Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- The martingale `∑_{j ≤ n} Z_j / (j + 1)`. -/
private noncomputable def weightedSum (p : AddressLaw A) (n : ℕ) (α : ℕ → A) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), centred p α j / (j + 1)

omit [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
private theorem weightedSum_dependsOn (p : AddressLaw A) (n : ℕ) :
    DependsOn (weightedSum p n) (Iio (n + 1)) := fun _ _ h ↦
  Finset.sum_congr rfl fun j hj ↦ congrArg (· / ((j : ℝ) + 1)) <| centred_dependsOn p j fun i hi ↦
    h i ((mem_Iio.1 hi).trans_le (Finset.mem_range.1 hj))

private theorem martingale_weightedSum (p : AddressLaw A) :
    Martingale (weightedSum p) (Filtration.piLE (X := fun _ : ℕ ↦ A)) (p : Measure (ℕ → A)) := by
  refine martingale_of_setIntegral_eq_succ
    (fun n ↦ (measurable_piLE_of_dependsOn (weightedSum_dependsOn p n)).stronglyMeasurable)
    (fun n ↦ integrable_of_dependsOn p (weightedSum_dependsOn p n)) fun n s hs ↦ ?_
  have hs' : DependsOn (s.indicator fun _ ↦ (1 : ℝ)) (Iio (n + 1)) :=
    (Measurable.dependsOn_of_piLE (i := n) (measurable_const.indicator hs)).mono fun i hi ↦
      Nat.lt_succ_of_le hi
  have hm : MeasurableSet s := (Filtration.piLE (X := fun _ : ℕ ↦ A)).le n s hs
  have h (α : ℕ → A) : weightedSum p (n + 1) α =
      weightedSum p n α + centred p α (n + 1) / ((n + 1 : ℕ) + 1) := Finset.sum_range_succ _ _
  simp only [h]
  have hc := integrable_of_dependsOn p (centred_dependsOn p (n + 1))
  rw [integral_add (integrable_of_dependsOn p (weightedSum_dependsOn p n)).integrableOn
    (hc.div_const _).integrableOn, integral_div, left_eq_add]
  have h0 := integral_mul_centred p hs'
  rw [← integral_indicator hm, div_eq_zero_iff]
  refine .inl ((integral_congr_ae (.of_forall fun α ↦ ?_)).trans h0)
  by_cases hα : α ∈ s <;> simp [hα]

private theorem integral_weightedSum_sq_le (p : AddressLaw A) (n : ℕ) :
    ∫ α, weightedSum p n α ^ 2 ∂(p : Measure (ℕ → A)) ≤ 4 * Fintype.card A * (2 - 1 / ((n : ℝ) + 1)) := by
  induction n with
  | zero =>
    have h := integral_centred_sq_le p 0
    simpa [weightedSum] using h.trans (by norm_num)
  | succ n ih =>
    have h (α : ℕ → A) : weightedSum p (n + 1) α ^ 2 = weightedSum p n α ^ 2 +
        2 / ((n + 1 : ℕ) + 1) * (weightedSum p n α * centred p α (n + 1)) +
          centred p α (n + 1) ^ 2 / ((n + 1 : ℕ) + 1) ^ 2 := by
      rw [show weightedSum p (n + 1) α = weightedSum p n α + centred p α (n + 1) / ((n + 1 : ℕ) + 1) from
        Finset.sum_range_succ _ _, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
      ring
    have d1 := weightedSum_dependsOn p n
    have d2 := centred_dependsOn p (n + 1)
    have hle : Iio (n + 1) ⊆ Iio (n + 1 + 1) := Iio_subset_Iio (Nat.le_succ _)
    have i1 := integrable_of_dependsOn p (f := fun α ↦ weightedSum p n α ^ 2)
      fun α β h ↦ congrArg (· ^ 2) (d1 h)
    have i2 := integrable_of_dependsOn p (f := fun α ↦ weightedSum p n α * centred p α (n + 1))
      fun α β h ↦ congrArg₂ (· * ·) (d1.mono hle h) (d2 h)
    have i3 := integrable_of_dependsOn p (f := fun α ↦ centred p α (n + 1) ^ 2)
      fun α β h ↦ congrArg (· ^ 2) (d2 h)
    simp only [h]
    rw [integral_add (f := fun α ↦ weightedSum p n α ^ 2 + 2 / (((n + 1 : ℕ) : ℝ) + 1) *
      (weightedSum p n α * centred p α (n + 1))) (i1.add (i2.const_mul _)) (i3.div_const _),
      integral_add i1 (i2.const_mul _), integral_const_mul, integral_mul_centred p d1, mul_zero, add_zero, integral_div]
    have h3 := integral_centred_sq_le p (n + 1)
    set K := 4 * (Fintype.card A : ℝ)
    have hK : 0 ≤ K := by positivity
    have h4 : 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    calc _ ≤ K * (2 - 1 / ((n : ℝ) + 1)) + K * (1 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2) := by
          rw [mul_one_div]
          gcongr
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left h4 hK]

/-- Almost every address has only digits of positive conditional probability. -/
theorem ae_digitProb_ne_zero (p : AddressLaw A) :
    ∀ᵐ α ∂(p : Measure (ℕ → A)), ∀ n, digitProb (condLaw p α n) (α n) ≠ 0 := by
  filter_upwards [One.Pair.ae_cylinder_ne_zero p] with α hα n h
  have h1 := measureReal_cylinder_succ p α n
  rw [h, mul_zero, measureReal_eq_zero_iff] at h1
  exact hα _ h1

/-- **The information of an address.** For `p`-almost every `α`,
`n⁻¹ (-log₃ p([α|n]) - ∑_{j<n} H₃(w_j)) → 0`, with `w_j` the conditional law of `α_j` given the digits
before it. -/
theorem ae_tendsto_information (p : AddressLaw A) :
    ∀ᵐ α ∂(p : Measure (ℕ → A)), Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      (-Real.logb 3 ((p : Measure (ℕ → A)).real (cylinder α n)) -
        ∑ j ∈ Finset.range n, digitEntropy (condLaw p α j))) atTop (𝓝 0) := by
  set K := 4 * (Fintype.card A : ℝ) with hK
  have hbdd (n : ℕ) : eLpNorm (weightedSum p n) 1 (p : Measure (ℕ → A)) ≤ (1 + 2 * K).toNNReal := by
    have hi := integrable_of_dependsOn p (weightedSum_dependsOn p n)
    have hi2 := integrable_of_dependsOn p (f := fun α ↦ weightedSum p n α ^ 2)
      fun α β h ↦ congrArg (· ^ 2) (weightedSum_dependsOn p n h)
    rw [eLpNorm_one_eq_lintegral_enorm hi.1, ← ofReal_integral_norm_eq_lintegral_enorm hi]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (integral_mono hi.norm ((integrable_const 1).add hi2) fun α ↦ ?_).trans ?_
    · change |weightedSum p n α| ≤ 1 + weightedSum p n α ^ 2
      nlinarith only [sq_nonneg (|weightedSum p n α| - 1), sq_abs (weightedSum p n α)]
    · rw [integral_add' (integrable_const 1) hi2]
      have h := integral_weightedSum_sq_le p n
      have h' : 0 ≤ K * (1 / ((n : ℝ) + 1)) := by positivity
      simp only [integral_const, probReal_univ, one_smul]
      linarith
  filter_upwards [(martingale_weightedSum p).submartingale.exists_ae_tendsto_of_bdd hbdd,
    ae_digitProb_ne_zero p] with α ⟨c, hc⟩ hα
  refine (tendsto_average_of_tendsto_sum_div (a := centred p α) ((tendsto_add_atTop_iff_nat 1).1 hc)).congr
    fun n ↦ ?_
  rw [measureReal_cylinder_eq_prod, Real.logb_prod _ _ fun j _ ↦ hα j, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib]
  rfl

end ScalarMultifractal.Stationary
