module

public import ScalarMultifractal.Stationary.State.Attainable
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Laws given by the masses of the words of length `n` (Section 10b.1, Steps 4 and 6)

Source: `sections/10b-heights.tex:30-36`. The averaged laws and the informations at `n` depend only on
the masses `R_n(v)` of the words `v` of length `n`. Every probability vector on these words is the
vector of masses of a law on the addresses. The entropy `h_n` is concave and `I_n` is linear, so the
relative entropy of a mixture is at most the mean of the relative entropies. -/

public section

open MeasureTheory Set PiNat Filter Topology InformationTheory
open ScalarMultifractal.One.Pair (measurableSet_cylinder)
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ScalarMultifractal.Stationary

variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A]

/-- The mass `R_n(v)` of the word `v` of length `n`. -/
@[expose] noncomputable def wordMass (R : AddressLaw A) (n : ℕ) (v : Fin n → A) : ℝ :=
  (R : Measure (ℕ → A)).real (cylinder (extendWord v) n)

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
theorem wordMass_nonneg (R : AddressLaw A) (n : ℕ) (v : Fin n → A) : 0 ≤ wordMass R n v := measureReal_nonneg

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] in
theorem extendWord_restrict {n : ℕ} (v : Fin n → A) : (fun i : Fin n ↦ extendWord v i) = v :=
  funext fun i ↦ by simp [extendWord]

theorem wordLaw_real_singleton (R : AddressLaw A) (n : ℕ) (v : Fin n → A) :
    (wordLaw R n).real {v} = wordMass R n v := by
  have h := wordLaw_singleton R n (extendWord v)
  rw [extendWord_restrict] at h
  rw [measureReal_def, h]
  rfl

theorem sum_wordMass (R : AddressLaw A) (n : ℕ) : ∑ v, wordMass R n v = 1 := by
  have h := integral_eq_sum_word R (n := n) (f := fun _ ↦ 1) fun _ _ _ ↦ rfl
  simpa [wordMass] using h.symm

/-- Absolute continuity of the laws of the words. -/
theorem wordLaw_ac_iff {P R : AddressLaw A} {n : ℕ} :
    wordLaw R n ≪ wordLaw P n ↔ ∀ v, wordMass P n v = 0 → wordMass R n v = 0 := by
  have h (S : AddressLaw A) (v : Fin n → A) : wordMass S n v = 0 ↔ wordLaw S n {v} = 0 := by
    rw [← wordLaw_real_singleton, measureReal_eq_zero_iff]
  simp only [h]
  refine ⟨fun hac v hv ↦ hac hv, fun hv E hE ↦ ?_⟩
  rw [← biUnion_of_singleton E, measure_biUnion_null_iff (to_countable E)] at hE ⊢
  exact fun v hvE ↦ hv v (hE v hvE)

/-- Every probability vector on the words of length `n` is given by a law on the addresses. -/
theorem exists_wordMass_eq {n : ℕ} {r : (Fin n → A) → ℝ} (h0 : ∀ v, 0 ≤ r v) (h1 : ∑ v, r v = 1) :
    ∃ R : AddressLaw A, ∀ v, wordMass R n v = r v := by
  classical
  let m : Measure (ℕ → A) := ∑ v, ENNReal.ofReal (r v) • Measure.dirac (extendWord v)
  have hm : IsProbabilityMeasure m := ⟨by
    simp only [m, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun v _ ↦ h0 v, h1, ENNReal.ofReal_one]⟩
  refine ⟨⟨m, hm⟩, fun v ↦ ?_⟩
  change (m (cylinder (extendWord v) n)).toReal = r v
  have h (w : Fin n → A) : extendWord w ∈ cylinder (extendWord v) n ↔ w = v := by
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ self_mem_cylinder _ _⟩
    rw [← extendWord_restrict w, ← extendWord_restrict v]
    exact funext fun i ↦ h i i.2
  simp only [m, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_cylinder _ _)]
  rw [Finset.sum_eq_single v fun w _ hw ↦ by rw [indicator_of_notMem (mt (h w).1 hw), mul_zero]]
  · rw [indicator_of_mem ((h v).2 rfl), Pi.one_apply, mul_one, ENNReal.toReal_ofReal (h0 v)]
  · simp

/-! ### Informations -/

theorem meanInformation_eq_sum (P R : AddressLaw A) (n : ℕ) : meanInformation P R n =
    (n : ℝ)⁻¹ * ∑ v, wordMass R n v * -Real.logb 3 (wordMass P n v) := by
  rw [meanInformation, integral_eq_sum_word R (n := n) fun α β h ↦ ?_]
  · rfl
  · rw [mem_cylinder_iff_eq.1 (mem_cylinder_iff.2 h)]

omit [Nonempty A] in
theorem klDiv_wordLaw_ne_top {P R : AddressLaw A} {n : ℕ} (hac : wordLaw R n ≪ wordLaw P n) :
    klDiv (wordLaw R n) (wordLaw P n) ≠ ⊤ :=
  klDiv_ne_top hac .of_finite

/-- The relative entropy per digit tends to zero if `I_n(R_n) - h_n(R_n)` does. -/
theorem tendsto_klDiv_of_sub {P : AddressLaw A} {R : ℕ → AddressLaw A} {φ : ℕ → ℕ}
    (hac : ∀ k, wordLaw (R k) (φ k) ≪ wordLaw P (φ k)) (hφ : ∀ k, φ k ≠ 0)
    (h : Tendsto (fun k ↦ meanInformation P (R k) (φ k) - meanInformation (R k) (R k) (φ k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ klDiv (wordLaw (R k) (φ k)) (wordLaw P (φ k)) / (φ k : ℝ≥0∞)) atTop (𝓝 0) := by
  have h1 := ENNReal.tendsto_ofReal (h.const_mul (Real.log 3))
  rw [mul_zero, ENNReal.ofReal_zero] at h1
  refine h1.congr fun k ↦ ?_
  have hk : (0 : ℝ) < φ k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (hφ k))
  rw [← ENNReal.ofReal_toReal (klDiv_wordLaw_ne_top (hac k)), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_div_of_pos hk, toReal_klDiv_wordLaw (hac k)]
  congr 1
  field_simp

/-- **Mixtures.** `I_n` is linear and `h_n` is concave. -/
theorem exists_mixture {P R₁ R₂ : AddressLaw A} {n : ℕ} (h₁ : wordLaw R₁ n ≪ wordLaw P n)
    (h₂ : wordLaw R₂ n ≪ wordLaw P n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ R : AddressLaw A, wordLaw R n ≪ wordLaw P n ∧
      meanInformation P R n = a * meanInformation P R₁ n + b * meanInformation P R₂ n ∧
      a * meanInformation R₁ R₁ n + b * meanInformation R₂ R₂ n ≤ meanInformation R R n := by
  obtain ⟨R, hR⟩ := exists_wordMass_eq (n := n) (r := fun v ↦ a * wordMass R₁ n v + b * wordMass R₂ n v)
    (fun v ↦ add_nonneg (mul_nonneg ha (wordMass_nonneg _ _ _)) (mul_nonneg hb (wordMass_nonneg _ _ _)))
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_wordMass, sum_wordMass,
      mul_one, mul_one, hab])
  refine ⟨R, wordLaw_ac_iff.2 fun v hv ↦ ?_, ?_, ?_⟩
  · rw [hR, wordLaw_ac_iff.1 h₁ v hv, wordLaw_ac_iff.1 h₂ v hv, mul_zero, mul_zero, add_zero]
  · simp only [meanInformation_eq_sum, hR, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  · have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hneg (S : AddressLaw A) (v : Fin n → A) : wordMass S n v * -Real.logb 3 (wordMass S n v) =
        (Real.log 3)⁻¹ * Real.negMulLog (wordMass S n v) := by
      rw [Real.negMulLog, Real.logb]
      ring
    simp only [meanInformation_eq_sum, hneg, ← Finset.mul_sum]
    have key : a * ∑ v, Real.negMulLog (wordMass R₁ n v) + b * ∑ v, Real.negMulLog (wordMass R₂ n v) ≤
        ∑ v, Real.negMulLog (wordMass R n v) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      rw [hR]
      exact Real.concaveOn_negMulLog.2 (wordMass_nonneg R₁ n v) (wordMass_nonneg R₂ n v) ha hb hab
    have := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ (n : ℝ)⁻¹ * (Real.log 3)⁻¹)
    linarith

/-! ### Attainable laws -/

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

/-- Laws which are given only along the subsequence are enough for an attainable law. -/
theorem isAttainable_of_tendsto {θ : A → G → G} {x : State A G} {Q : ProbabilityMeasure (State A G)}
    {R : ℕ → AddressLaw A} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hac : ∀ k, wordLaw (R k) (φ k) ≪ wordLaw x.1 (φ k))
    (hKL : Tendsto (fun k ↦ klDiv (wordLaw (R k) (φ k)) (wordLaw x.1 (φ k)) / (φ k : ℝ≥0∞)) atTop (𝓝 0))
    (hQ : Tendsto (fun k ↦ avgLaw θ x (R k) (φ k)) atTop (𝓝 Q)) : IsAttainable θ x Q := by
  have h (k : ℕ) : Function.extend φ R (fun _ ↦ x.1) (φ k) = R k := hφ.injective.extend_apply _ _ _
  refine ⟨Function.extend φ R fun _ ↦ x.1, φ, hφ, fun n ↦ ?_, by simpa only [h], by simpa only [h]⟩
  by_cases hn : ∃ k, φ k = n
  · obtain ⟨k, rfl⟩ := hn
    rw [h]
    exact hac k
  · rw [Function.extend_apply' _ _ _ hn]

end ScalarMultifractal.Stationary
