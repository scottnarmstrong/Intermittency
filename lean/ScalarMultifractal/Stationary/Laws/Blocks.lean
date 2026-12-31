module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import ScalarMultifractal.Stationary.Laws.Words
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Basic

/-! # Exponential moments of window sums and the entropy inequality (Section 10b.1, Step 7)

Source: `sections/10b-heights.tex:44`. For an independent sequence with the law `π`, the sum of `f` over all
windows of length `k` splits into `k` sums over disjoint windows. The source applies Hölder's inequality to
them; the convexity of the exponential gives the same bound. The entropy inequality compares a law of words
with the uniform law. -/

public section

open MeasureTheory hiding cylinder
open ProbabilityTheory Set Filter Topology
open PiNat (cylinder)
open scoped ENNReal NNReal

namespace ScalarMultifractal.Stationary

section Blocks

variable {Y : Type*} [MeasurableSpace Y] {π : Measure Y} [IsProbabilityMeasure π] {k : ℕ} {f : (Fin k → Y) → ℝ}

private theorem integral_exp_blocks (hf : Measurable f) (r m : ℕ) :
    ∫ y, Real.exp (∑ i ∈ Finset.range m, f fun l ↦ y (r + (i * k + l))) ∂(Measure.infinitePi fun _ : ℕ ↦ π) =
      (∫ p, Real.exp (f p) ∂(Measure.pi fun _ : Fin k ↦ π)) ^ m := by
  let ν : Measure (Fin k → Y) := Measure.infinitePi fun _ ↦ π
  have hinj : Function.Injective fun p : (_ : ℕ) × Fin k ↦ r + (p.1 * k + p.2) := by
    rintro ⟨i, l⟩ ⟨i', l'⟩ h
    have hk : 0 < k := l.pos
    have h1 : i * k + l = i' * k + l' := Nat.add_left_cancel h
    have h2 : i = i' := by
      have h3 := congrArg (· / k) h1
      simpa [mul_comm _ k, Nat.mul_add_div hk, Nat.div_eq_of_lt l.2, Nat.div_eq_of_lt l'.2] using h3
    subst h2
    have h4 : l = l' := Fin.ext (Nat.add_left_cancel h1)
    rw [h4]
  have h1 := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ π) hinj
  have h2 : (Measure.infinitePi fun _ : ℕ ↦ π).map (fun y i (l : Fin k) ↦ y (r + (i * k + l))) =
      Measure.infinitePi fun _ : ℕ ↦ ν := by
    rw [← Measure.infinitePi_map_piCurry (fun (_ : ℕ) (_ : Fin k) ↦ π), ← h1,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have h3 : ∫ y, Real.exp (∑ i ∈ Finset.range m, f fun l ↦ y (r + (i * k + l)))
      ∂(Measure.infinitePi fun _ : ℕ ↦ π) =
      ∫ b : ℕ → Fin k → Y, Real.exp (∑ i ∈ Finset.range m, f (b i)) ∂(Measure.infinitePi fun _ : ℕ ↦ ν) := by
    rw [← h2, integral_map (Measurable.aemeasurable (by fun_prop))]
    exact (Finset.measurable_fun_sum _ fun i _ ↦ hf.comp (measurable_pi_apply i)).exp.aestronglyMeasurable
  have h4 := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ ↦ f) fun _ ↦ hf).mgf_sum (t := 1)
    (fun i ↦ hf.comp (measurable_pi_apply i)) (Finset.range m)
  have h5 (i : ℕ) : ∫ b : ℕ → Fin k → Y, Real.exp (f (b i)) ∂(Measure.infinitePi fun _ : ℕ ↦ ν) =
      ∫ p, Real.exp (f p) ∂ν := by
    conv_rhs => rw [← Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) i]
    rw [integral_map (measurable_pi_apply i).aemeasurable hf.exp.aestronglyMeasurable]
  simp only [mgf, one_mul, Finset.sum_apply, h5, Finset.prod_const, Finset.card_range] at h4
  rw [h3, h4]
  simp only [ν, Measure.infinitePi_eq_pi]

omit [MeasurableSpace Y] in
private theorem sum_range_mul_eq (g : ℕ → ℝ) (m k : ℕ) :
    ∑ j ∈ Finset.range (m * k), g j = ∑ r ∈ Finset.range k, ∑ i ∈ Finset.range m, g (r + i * k) := by
  rw [Finset.sum_comm]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    exact congrArg _ (Finset.sum_congr rfl fun r _ ↦ by rw [add_comm])

/-- **The exponential moment of the window sums.** -/
theorem integral_exp_windows_le (hk : k ≠ 0) (hf : Measurable f) {B : ℝ} (hB : ∀ p, |f p| ≤ B) (m : ℕ) :
    ∫ y, Real.exp ((k : ℝ)⁻¹ * ∑ j ∈ Finset.range (m * k), f fun l ↦ y (j + l))
        ∂(Measure.infinitePi fun _ : ℕ ↦ π) ≤
      (∫ p, Real.exp (f p) ∂(Measure.pi fun _ : Fin k ↦ π)) ^ m := by
  let S (r : ℕ) (y : ℕ → Y) : ℝ := ∑ i ∈ Finset.range m, f fun l ↦ y (r + (i * k + l))
  have hSm (r : ℕ) : Measurable (S r) := Finset.measurable_fun_sum _ fun i _ ↦ hf.comp (by fun_prop)
  have hSB (r : ℕ) (y : ℕ → Y) : |S r y| ≤ m * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun i _ ↦ hB _).trans_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul]
  have hi (r : ℕ) : Integrable (fun y ↦ (k : ℝ)⁻¹ * Real.exp (S r y)) (Measure.infinitePi fun _ : ℕ ↦ π) :=
    (Integrable.of_bound (hSm r).exp.aestronglyMeasurable (Real.exp (m * B)) (.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (hSB r y)))).const_mul _
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have hle (y : ℕ → Y) : Real.exp ((k : ℝ)⁻¹ * ∑ j ∈ Finset.range (m * k), f fun l ↦ y (j + l)) ≤
      ∑ r ∈ Finset.range k, (k : ℝ)⁻¹ * Real.exp (S r y) := by
    rw [sum_range_mul_eq, Finset.mul_sum]
    have h := convexOn_exp.map_sum_le (t := Finset.range k) (w := fun _ ↦ (k : ℝ)⁻¹) (p := fun r ↦ S r y)
      (fun _ _ ↦ by positivity) (by simp [hk0]) fun _ _ ↦ mem_univ _
    simpa only [S, smul_eq_mul, add_assoc] using h
  refine (integral_mono_of_nonneg (.of_forall fun y ↦ (Real.exp_pos _).le)
    (integrable_finsetSum _ fun r _ ↦ hi r) (.of_forall hle)).trans_eq ?_
  rw [integral_finsetSum _ fun r _ ↦ hi r]
  simp only [integral_const_mul, S, integral_exp_blocks hf, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hk0, one_mul]

end Blocks

/-- Nonnegative functions with means at most one grow almost surely at most polynomially. -/
theorem ae_eventually_le_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    (h0 : ∀ n ω, 0 ≤ X n ω) (hi : ∀ n, Integrable (X n) μ) (h1 : ∀ n, ∫ ω, X n ω ∂μ ≤ 1) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, X n ω ≤ ((n : ℝ) + 1) ^ 2 := by
  let w (n : ℕ) : ℝ := (((n : ℝ) + 1) ^ 2)⁻¹
  have hw (n : ℕ) : 0 ≤ w n := by positivity
  have hs : Summable w := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 (one_lt_two : 1 < 2))
    simpa only [w, Nat.cast_add, Nat.cast_one] using h
  have hae (n : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal (w n * X n ω)) μ :=
    ((hi n).const_mul _).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hfin : ∫⁻ ω, ∑' n, ENNReal.ofReal (w n * X n ω) ∂μ ≠ ∞ := by
    rw [lintegral_tsum hae]
    refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n ↦ ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal ((hi n).const_mul _) (.of_forall fun ω ↦ mul_nonneg (hw n) (h0 n ω)),
      integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (hw n) (h1 n))
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hae) hfin] with ω hω
  filter_upwards [(ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne).eventually (ge_mem_nhds one_pos)] with n hn
  have h2 : w n * X n ω ≤ 1 := ENNReal.ofReal_le_one.1 hn
  have h3 : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
  have h4 := mul_le_mul_of_nonneg_left h2 h3.le
  rwa [← mul_assoc, mul_inv_cancel₀ h3.ne', one_mul, mul_one] at h4

/-! ### The uniform law of the addresses -/

variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A]

/-- The uniform law `u` on the digits. -/
@[expose] noncomputable def uniformDigit (A : Type*) [MeasurableSpace A] : Measure A := uniformOn univ

instance : IsProbabilityMeasure (uniformDigit A) := isProbabilityMeasure_uniformOn finite_univ univ_nonempty

omit [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] [Nonempty A] in
theorem uniformDigit_real_singleton [MeasurableSingletonClass A] (i : A) :
    (uniformDigit A).real {i} = (Fintype.card A : ℝ)⁻¹ := by
  rw [measureReal_def, uniformDigit, uniformOn_univ, Measure.count_singleton]
  simp

/-- The law of the addresses with independent uniform digits. -/
@[expose] noncomputable def uniformAddress (A : Type*) [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] : AddressLaw A :=
  ⟨Measure.infinitePi fun _ ↦ uniformDigit A, inferInstance⟩

theorem wordMass_uniformAddress (n : ℕ) (v : Fin n → A) :
    wordMass (uniformAddress A) n v = ((Fintype.card A : ℝ) ^ n)⁻¹ := by
  have h : cylinder (extendWord v) n = Set.pi (Finset.range n) fun j ↦ {extendWord v j} := by
    ext α
    simp [PiNat.cylinder]
  have h1 : (Measure.infinitePi fun _ : ℕ ↦ uniformDigit A) (cylinder (extendWord v) n) =
      ∏ j ∈ Finset.range n, uniformDigit A {extendWord v j} := by
    rw [h, Measure.infinitePi_pi _ fun j _ ↦ measurableSet_singleton _]
  change ((Measure.infinitePi fun _ : ℕ ↦ uniformDigit A) (cylinder (extendWord v) n)).toReal = _
  rw [h1, ENNReal.toReal_prod, ← inv_pow]
  exact (Finset.prod_congr rfl fun j _ ↦ uniformDigit_real_singleton _).trans (by simp)

/-- **The entropy inequality** for functions of the first `n` digits, with respect to the uniform law. -/
theorem integral_le_log_integral_exp (R : AddressLaw A) {n : ℕ} (hn : n ≠ 0) {a : (ℕ → A) → ℝ}
    (ha : DependsOn a (Iio n)) : ∫ α, a α ∂(R : Measure (ℕ → A)) ≤
      n * (Real.log 3 * (Real.logb 3 (Fintype.card A) - meanInformation R R n)) +
        Real.log (∫ α, Real.exp (a α) ∂(uniformAddress A : Measure (ℕ → A))) := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hN : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 Fintype.card_pos
  set Z := ∑ v : Fin n → A, Real.exp (a (extendWord v)) with hZ
  have hZ0 : 0 < Z := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hU : ∫ α, Real.exp (a α) ∂(uniformAddress A : Measure (ℕ → A)) = ((Fintype.card A : ℝ) ^ n)⁻¹ * Z := by
    rw [integral_eq_sum_word (n := n) (uniformAddress A) fun α β h ↦ congrArg Real.exp (ha h), hZ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ congrArg (· * _) (wordMass_uniformAddress n v)
  obtain ⟨P, hP⟩ := exists_wordMass_eq (n := n) (r := fun v ↦ Real.exp (a (extendWord v)) / Z)
    (fun v ↦ by positivity) (by rw [← Finset.sum_div, ← hZ, div_self hZ0.ne'])
  have hac : wordLaw R n ≪ wordLaw P n := wordLaw_ac_iff.2 fun v hv ↦ by
    rw [hP] at hv
    exact absurd hv (div_pos (Real.exp_pos _) hZ0).ne'
  have h2 := toReal_klDiv_wordLaw hac ▸ ENNReal.toReal_nonneg
  have h4 : meanInformation P R n = (n : ℝ)⁻¹ * ((Real.log 3)⁻¹ *
      (Real.log Z - ∫ α, a α ∂(R : Measure (ℕ → A)))) := by
    rw [meanInformation_eq_sum, integral_eq_sum_word R ha]
    congr 1
    have h5 (v : Fin n → A) : wordMass R n v * -Real.logb 3 (wordMass P n v) =
        (Real.log 3)⁻¹ * (wordMass R n v * Real.log Z - wordMass R n v * a (extendWord v)) := by
      rw [hP, Real.logb, Real.log_div (Real.exp_pos _).ne' hZ0.ne', Real.log_exp]
      ring
    rw [Finset.sum_congr rfl fun v _ ↦ h5 v, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_wordMass, one_mul]
    rfl
  rw [h4] at h2
  have h6 : (n : ℝ) * Real.log 3 * ((n : ℝ)⁻¹ * ((Real.log 3)⁻¹ * (Real.log Z - ∫ α, a α ∂(R : Measure (ℕ → A)))) -
      meanInformation R R n) = Real.log Z - ∫ α, a α ∂(R : Measure (ℕ → A)) -
        n * Real.log 3 * meanInformation R R n := by
    field_simp
  have h7 : Real.log 3 * Real.logb 3 (Fintype.card A) = Real.log (Fintype.card A) :=
    mul_div_cancel₀ _ h3.ne'
  rw [h6] at h2
  rw [hU, Real.log_mul (inv_ne_zero (pow_pos hN n).ne') hZ0.ne', Real.log_inv, Real.log_pow, mul_sub, h7]
  linarith

end ScalarMultifractal.Stationary
