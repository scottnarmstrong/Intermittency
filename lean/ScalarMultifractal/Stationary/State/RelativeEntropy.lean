module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import ScalarMultifractal.Stationary.State.Information

/-! # Relative entropy of the laws of words (Section 10b.1, Step 3)

Source: `sections/10b-heights.tex:30-34`. For laws `R` and `P` on the addresses whose laws `R_n ≪ P_n` of
the first `n` digits are absolutely continuous, `D_KL(R_n ‖ P_n)` is the sum of the mean relative
entropies of the conditional digit laws, and equals `n log 3 (I_n(R) - h_n(R))`. A linear bound,
weaker than Pinsker's inequality, controls the mean distance of the conditional digit laws by the relative entropy. -/

public section

open MeasureTheory Set PiNat Filter Topology InformationTheory
open scoped ENNReal NNReal

namespace ScalarMultifractal.Stationary

variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
  [BorelSpace A]

/-- The law `p_n` of the first `n` digits. -/
@[expose] noncomputable def wordLaw (p : AddressLaw A) (n : ℕ) : Measure (Fin n → A) :=
  (p : Measure (ℕ → A)).map fun α i ↦ α i

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
theorem measurable_word (n : ℕ) : Measurable fun (α : ℕ → A) (i : Fin n) ↦ α i :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
instance (p : AddressLaw A) (n : ℕ) : IsProbabilityMeasure (wordLaw p n) := by
  unfold wordLaw
  infer_instance

theorem wordLaw_singleton (p : AddressLaw A) (n : ℕ) (α : ℕ → A) :
    wordLaw p n {fun i : Fin n ↦ α i} = (p : Measure (ℕ → A)) (cylinder α n) := by
  rw [wordLaw, Measure.map_apply (measurable_word n) (measurableSet_singleton _)]
  congr 1
  ext β
  simp only [mem_preimage, mem_singleton_iff, funext_iff, mem_cylinder_iff]
  exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h i i.2⟩

theorem cylinder_eq_zero_of_ac {P R : AddressLaw A} {n m : ℕ} (hac : wordLaw R n ≪ wordLaw P n) (hm : m ≤ n)
    {α : ℕ → A} (h : (P : Measure (ℕ → A)).real (cylinder α m) = 0) :
    (R : Measure (ℕ → A)).real (cylinder α m) = 0 := by
  have hc : cylinder α m = (fun (β : ℕ → A) (i : Fin n) ↦ β i) ⁻¹' {v | ∀ i : Fin n, (i : ℕ) < m → v i = α i} := by
    ext β
    simp only [mem_cylinder_iff, mem_preimage, mem_ofPred_eq]
    exact ⟨fun h i hi ↦ h i hi, fun h i hi ↦ h ⟨i, hi.trans_le hm⟩ hi⟩
  rw [measureReal_eq_zero_iff, hc, ← Measure.map_apply (measurable_word n) (toFinite _).measurableSet] at h ⊢
  exact hac h

/-- The relative entropy of laws on a finite set. -/
private theorem toReal_klDiv_eq_integral {E : Type*} [Finite E] [MeasurableSpace E]
    [MeasurableSingletonClass E] {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : μ ≪ ν) : (klDiv μ ν).toReal = ∫ v, Real.log (μ.real {v} / ν.real {v}) ∂μ := by
  rw [toReal_klDiv_of_measure_eq h (by simp)]
  refine integral_congr_ae (h.ae_le ?_)
  refine ae_iff.2 ((measure_null_iff_singleton (to_countable _)).2 fun v hv ↦ ?_)
  by_contra hν
  refine hv ?_
  have h1 : μ {v} = μ.rnDeriv ν v * ν {v} := by
    rw [← Measure.setLIntegral_rnDeriv h, lintegral_singleton]
  rw [llr]
  simp only [measureReal_def]
  rw [h1, ENNReal.toReal_mul, mul_div_cancel_right₀ _ (ENNReal.toReal_ne_zero.2 ⟨hν, measure_ne_top _ _⟩)]

/-! ### A linear bound for the distance -/

private theorem abs_sub_le_of_sq {r w ε : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w) (h : r ≠ 0 → w ≠ 0) (hε : 0 < ε) :
    |r - w| ≤ ε / 2 * (r + w) + ε⁻¹ * (r * Real.log (r / w) - r + w) := by
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 ≤ a ∧ a ^ 2 = r := ⟨√r, Real.sqrt_nonneg _, Real.sq_sqrt hr⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b, 0 ≤ b ∧ b ^ 2 = w := ⟨√w, Real.sqrt_nonneg _, Real.sq_sqrt hw⟩
  have key : (a - b) ^ 2 ≤ a ^ 2 * Real.log (a ^ 2 / b ^ 2) - a ^ 2 + b ^ 2 := by
    rcases ha.eq_or_lt with rfl | ha'
    · simp
    have hb' : 0 < b := hb.lt_of_ne fun e ↦ h (pow_pos ha' 2).ne' (by rw [← e]; simp)
    have h1 := Real.log_le_sub_one_of_pos (div_pos hb' ha')
    have h2 : Real.log (a ^ 2 / b ^ 2) = -(2 * Real.log (b / a)) := by
      rw [← div_pow, Real.log_pow, ← inv_div, Real.log_inv]
      push_cast
      ring
    have h3 : a ^ 2 * (b / a) = a * b := by field_simp
    rw [h2]
    nlinarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg a), h3]
  have h4 : |a ^ 2 - b ^ 2| = |a - b| * (a + b) := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  have h5 : |a - b| * (a + b) ≤ ε⁻¹ * (a - b) ^ 2 + ε / 4 * (a + b) ^ 2 := by
    have h6 := mul_nonneg (inv_nonneg.2 hε.le) (sq_nonneg (|a - b| - ε / 2 * (a + b)))
    have h7 : ε⁻¹ * (|a - b| - ε / 2 * (a + b)) ^ 2 =
        ε⁻¹ * |a - b| ^ 2 - |a - b| * (a + b) + ε / 4 * (a + b) ^ 2 := by
      field_simp
      ring
    rw [h7, sq_abs] at h6
    linarith
  have h8 : ε / 4 * (a + b) ^ 2 ≤ ε / 2 * (a ^ 2 + b ^ 2) := by
    nlinarith only [mul_nonneg hε.le (sq_nonneg (a - b))]
  rw [h4]
  linarith [mul_le_mul_of_nonneg_left key (inv_nonneg.2 hε.le)]

/-- The relative entropy of the laws of the first digit. -/
@[expose] noncomputable def digitKL (r w : AddressLaw A) : ℝ :=
  ∑ i, digitProb r i * Real.log (digitProb r i / digitProb w i)

/-- The distance of the laws of the first digit in `ℓ¹`, twice the total variation. -/
@[expose] noncomputable def digitDist (r w : AddressLaw A) : ℝ := ∑ i, |digitProb r i - digitProb w i|

private theorem digitDist_le {r w : AddressLaw A} (h : ∀ i, digitProb r i ≠ 0 → digitProb w i ≠ 0) {ε : ℝ}
    (hε : 0 < ε) : digitDist r w ≤ ε + ε⁻¹ * digitKL r w := by
  refine (Finset.sum_le_sum fun i _ ↦
    abs_sub_le_of_sq (digitProb_nonneg r i) (digitProb_nonneg w i) (h i) hε).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_digitProb, sum_digitProb, digitKL]
  ring

/-! ### The chain rule -/

variable [Nonempty A]

/-- `I_n(R) = -(n log 3)⁻¹ 𝔼_R log P_n`, the mean information of `P` along an `R`-sampled word of length
`n`. For `P = R` it is the entropy `h_n(R)`. -/
@[expose] noncomputable def meanInformation (P R : AddressLaw A) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∫ α, -Real.logb 3 ((P : Measure (ℕ → A)).real (cylinder α n)) ∂(R : Measure (ℕ → A))

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] [Nonempty A] in
private theorem information_dependsOn (P : AddressLaw A) (n : ℕ) :
    DependsOn (fun α ↦ -Real.logb 3 ((P : Measure (ℕ → A)).real (cylinder α n))) (Iio n) := fun α β h ↦ by
  change -Real.logb 3 ((P : Measure (ℕ → A)).real (cylinder α n)) = -Real.logb 3 ((P : Measure (ℕ → A)).real (cylinder β n))
  rw [mem_cylinder_iff_eq.1 (mem_cylinder_iff.2 h)]

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
/-- A function of the two conditional laws after `j` digits. -/
theorem dependsOn_condLaw₂ (P R : AddressLaw A) (j : ℕ) {E : Type*} (f : AddressLaw A → AddressLaw A → E) :
    DependsOn (fun α ↦ f (condLaw R α j) (condLaw P α j)) (Iio j) := fun _ _ h ↦
  congrArg₂ f (condLaw_dependsOn R j h) (condLaw_dependsOn P j h)

/-- The information of a word is the sum of the informations of its digits. -/
private theorem integral_information {P R : AddressLaw A} {n : ℕ}
    (h : ∀ᵐ α ∂(R : Measure (ℕ → A)), ∀ j < n, digitProb (condLaw P α j) (α j) ≠ 0) :
    ∫ α, -Real.logb 3 ((P : Measure (ℕ → A)).real (cylinder α n)) ∂(R : Measure (ℕ → A)) =
      ∑ j ∈ Finset.range n, ∫ α, ∑ i, digitProb (condLaw R α j) i *
        -Real.logb 3 (digitProb (condLaw P α j) i) ∂(R : Measure (ℕ → A)) := by
  have hd (j : ℕ) (i : A) : DependsOn (fun α ↦ -Real.logb 3 (digitProb (condLaw P α j) i)) (Iio j) :=
    dependsOn_condLaw₂ P R j fun _ q ↦ -Real.logb 3 (digitProb q i)
  have hd' (j : ℕ) : DependsOn (fun α ↦ -Real.logb 3 (digitProb (condLaw P α j) (α j))) (Iio (j + 1)) :=
    fun α β hαβ ↦ by
      change -Real.logb 3 (digitProb (condLaw P α j) (α j)) = -Real.logb 3 (digitProb (condLaw P β j) (β j))
      rw [hαβ j (Nat.lt_succ_self j)]
      exact hd j _ fun i hi ↦ hαβ i (Nat.lt_succ_of_lt hi)
  simp only [← fun j ↦ integral_digit R (hd j)]
  rw [← integral_finsetSum _ fun j _ ↦ integrable_of_dependsOn R (hd' j)]
  refine integral_congr_ae (h.mono fun α hα ↦ ?_)
  dsimp only
  rw [measureReal_cylinder_eq_prod, Real.logb_prod _ _ fun j hj ↦ hα j (Finset.mem_range.1 hj),
    Finset.sum_neg_distrib]

/-- Absolute continuity of the conditional digit laws. -/
theorem ae_digitProb_ne_zero_of_ac {P R : AddressLaw A} {n : ℕ} (hac : wordLaw R n ≪ wordLaw P n) :
    ∀ᵐ α ∂(R : Measure (ℕ → A)), ∀ j < n, ∀ i, digitProb (condLaw R α j) i ≠ 0 →
      digitProb (condLaw P α j) i ≠ 0 := by
  classical
  filter_upwards [ae_digitProb_ne_zero R] with α hα j hj i hi hP
  have hβ : ∀ k ∈ Iio j, Function.update α j i k = α k := fun k hk ↦ Function.update_of_ne (ne_of_lt hk) _ _
  have h0 : (P : Measure (ℕ → A)).real (cylinder (Function.update α j i) (j + 1)) = 0 := by
    rw [measureReal_cylinder_succ, show condLaw P (Function.update α j i) j = condLaw P α j from
      condLaw_dependsOn P j hβ, Function.update_self, hP, mul_zero]
  have h1 := cylinder_eq_zero_of_ac hac (Nat.succ_le_of_lt hj) h0
  rw [measureReal_cylinder_succ, show condLaw R (Function.update α j i) j = condLaw R α j from
    condLaw_dependsOn R j hβ, Function.update_self, mem_cylinder_iff_eq.1 (mem_cylinder_iff.2 hβ),
    measureReal_cylinder_eq_prod] at h1
  exact (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ ↦ hα k) hi) h1

/-- `h_n(R) = n⁻¹ ∑_{j<n} 𝔼_R H₃(r_j)`. -/
theorem meanInformation_self (R : AddressLaw A) (n : ℕ) : meanInformation R R n =
    (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ∫ α, digitEntropy (condLaw R α j) ∂(R : Measure (ℕ → A)) := by
  rw [meanInformation, integral_information ((ae_digitProb_ne_zero R).mono fun α h j _ ↦ h j)]
  simp only [digitEntropy, mul_neg, Finset.sum_neg_distrib]

variable {P R : AddressLaw A} {n : ℕ}

/-- **The chain rule**, first part: `D_KL(R_n ‖ P_n) = n log 3 (I_n(R) - h_n(R))`. -/
theorem toReal_klDiv_wordLaw (hac : wordLaw R n ≪ wordLaw P n) :
    (klDiv (wordLaw R n) (wordLaw P n)).toReal =
      n * Real.log 3 * (meanInformation P R n - meanInformation R R n) := by
  have hR (α : ℕ → A) : (wordLaw R n).real {fun i : Fin n ↦ α i} = (R : Measure (ℕ → A)).real (cylinder α n) := by
    rw [measureReal_def, wordLaw_singleton, measureReal_def]
  have hP (α : ℕ → A) : (wordLaw P n).real {fun i : Fin n ↦ α i} = (P : Measure (ℕ → A)).real (cylinder α n) := by
    rw [measureReal_def, wordLaw_singleton, measureReal_def]
  have hmap (f : (Fin n → A) → ℝ) : ∫ v, f v ∂wordLaw R n = ∫ α, f fun i ↦ α i ∂(R : Measure (ℕ → A)) :=
    integral_map (measurable_word n).aemeasurable (measurable_of_countable _).aestronglyMeasurable
  rw [toReal_klDiv_eq_integral hac, hmap]
  simp only [hR, hP]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  rw [meanInformation, meanInformation, ← mul_sub, ← integral_sub
    (integrable_of_dependsOn R (information_dependsOn P n)) (integrable_of_dependsOn R (information_dependsOn R n)),
    mul_right_comm, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hn.ne'), ← integral_mul_const]
  refine integral_congr_ae ((ae_digitProb_ne_zero R).mono fun α hα ↦ ?_)
  have h1 : (R : Measure (ℕ → A)).real (cylinder α n) ≠ 0 := by
    rw [measureReal_cylinder_eq_prod]
    exact Finset.prod_ne_zero_iff.2 fun k _ ↦ hα k
  have h2 := mt (cylinder_eq_zero_of_ac hac le_rfl) h1
  have h3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  dsimp only
  rw [Real.log_div h1 h2, Real.logb, Real.logb]
  field_simp
  ring

/-- **The chain rule**, second part: `D_KL(R_n ‖ P_n) = ∑_{j<n} 𝔼_R D_KL(r_j ‖ w_j)`. -/
theorem toReal_klDiv_wordLaw_eq_sum (hac : wordLaw R n ≪ wordLaw P n) :
    (klDiv (wordLaw R n) (wordLaw P n)).toReal =
      ∑ j ∈ Finset.range n, ∫ α, digitKL (condLaw R α j) (condLaw P α j) ∂(R : Measure (ℕ → A)) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [toReal_klDiv_wordLaw hac]
  have hae := ae_digitProb_ne_zero_of_ac hac
  have h3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [toReal_klDiv_wordLaw hac, meanInformation_self, meanInformation, ← mul_sub, integral_information
    (by filter_upwards [hae, ae_digitProb_ne_zero R] with α h h' j hj using h j hj _ (h' j)),
    ← Finset.sum_sub_distrib, mul_right_comm, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hn.ne'),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← integral_sub (integrable_of_dependsOn R (dependsOn_condLaw₂ P R j fun r w ↦
      ∑ i, digitProb r i * -Real.logb 3 (digitProb w i)))
    (integrable_of_dependsOn R (dependsOn_condLaw₂ P R j fun r _ ↦ digitEntropy r)), ← integral_mul_const]
  refine integral_congr_ae (hae.mono fun α hα ↦ ?_)
  dsimp only
  rw [digitEntropy, sub_neg_eq_add, ← Finset.sum_add_distrib, Finset.sum_mul, digitKL]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hr : digitProb (condLaw R α j) i = 0
  · simp [hr]
  · rw [Real.log_div hr (hα j (Finset.mem_range.1 hj) i hr), Real.logb, Real.logb]
    field_simp
    ring

/-- **The perturbation bound.** The mean distance of the conditional digit laws is small if the relative
entropy per digit is small. -/
theorem sum_integral_digitDist_le (hac : wordLaw R n ≪ wordLaw P n) {ε : ℝ} (hε : 0 < ε) :
    ∑ j ∈ Finset.range n, ∫ α, digitDist (condLaw R α j) (condLaw P α j) ∂(R : Measure (ℕ → A)) ≤
      n * ε + ε⁻¹ * (klDiv (wordLaw R n) (wordLaw P n)).toReal := by
  have hae := ae_digitProb_ne_zero_of_ac hac
  rw [toReal_klDiv_wordLaw_eq_sum hac, Finset.mul_sum,
    show (n : ℝ) * ε = ∑ j ∈ Finset.range n, ε by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hi := integrable_of_dependsOn R (dependsOn_condLaw₂ P R j digitKL)
  refine (integral_mono_ae (integrable_of_dependsOn R (dependsOn_condLaw₂ P R j digitDist))
    ((integrable_const ε).add (hi.const_mul ε⁻¹))
    (hae.mono fun α hα ↦ digitDist_le (hα j (Finset.mem_range.1 hj)) hε)).trans_eq ?_
  rw [integral_add' (integrable_const ε) (hi.const_mul _), integral_const_mul]
  simp

end ScalarMultifractal.Stationary
