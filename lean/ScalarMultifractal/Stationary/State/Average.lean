module

public import ScalarMultifractal.Stationary.State.Chain
public import ScalarMultifractal.Stationary.State.RelativeEntropy

/-! # Averaged laws of the states and attainable laws (Section 10b.1, Step 3)

Source: `sections/10b-heights.tex:12` and `30-34`. The digits of an address are sampled by a law `R`, and
`avgLaw θ x R n` averages the laws of the states `X_0 = x, …, X_{n-1}`. If the relative entropy of the words
of length `n` with respect to `x.1` is `o(n)`, the digits are distributed by the transition on average.
So every weak limit is stationary, and its mean entropy is the limit of the informations and of the
entropies of the words. -/

public section

open MeasureTheory Set PiNat Filter Topology InformationTheory ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ScalarMultifractal.Stationary

variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A] {G : Type*} [TopologicalSpace G] [MeasurableSpace G]

theorem measurable_states [BorelSpace G] [SecondCountableTopology G] (θ : A → G → G) (x : State A G) (n : ℕ) :
    Measurable fun α ↦ states θ x α n :=
  (continuous_of_dependsOn (states_dependsOn θ x n)).measurable

open Classical in
/-- The average of the laws of the states `X_0, …, X_{n-1}` along an `R`-sampled address (the point mass
at `x` for `n = 0`). -/
noncomputable def avgLaw (θ : A → G → G) (x : State A G) (R : AddressLaw A) (n : ℕ) :
    ProbabilityMeasure (State A G) :=
  ⟨if n = 0 then Measure.dirac x else
    (n : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range n, (R : Measure (ℕ → A)).map fun α ↦ states θ x α j, by
    split_ifs with hn
    · infer_instance
    · refine ⟨?_⟩
      rw [Measure.smul_apply, Measure.finsetSum_apply, Finset.sum_congr rfl fun j _ ↦ measure_univ]
      simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hn) (ENNReal.natCast_ne_top n)]⟩

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] [TopologicalSpace G] in
theorem coe_avgLaw (θ : A → G → G) (x : State A G) (R : AddressLaw A) {n : ℕ} (hn : n ≠ 0) :
    (avgLaw θ x R n : Measure (State A G)) =
      (n : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range n, (R : Measure (ℕ → A)).map fun α ↦ states θ x α j := by
  rw [avgLaw]
  exact ite_eq_right hn

variable [BorelSpace G] [SecondCountableTopology G]

theorem integral_avgLaw (θ : A → G → G) (x : State A G) (R : AddressLaw A) {n : ℕ} (hn : n ≠ 0)
    (f : State A G →ᵇ ℝ) : ∫ y, f y ∂(avgLaw θ x R n : Measure (State A G)) =
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ∫ α, f (states θ x α j) ∂(R : Measure (ℕ → A)) := by
  have h (j : ℕ) : IsFiniteMeasure ((R : Measure (ℕ → A)).map fun α ↦ states θ x α j) := inferInstance
  rw [coe_avgLaw θ x R hn, integral_smul_measure, integral_finsetSum_measure fun j _ ↦ f.integrable _,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ integral_map (measurable_states θ x j).aemeasurable
    f.continuous.measurable.aestronglyMeasurable

/-- **The mean of `Kf - f`.** If the digits are sampled by `R`, the averaged law is stationary up to the
mean distance of the conditional digit laws and the boundary term `2 / n`. -/
theorem abs_integral_chainMean_sub_le {θ : A → G → G} (hθ : ∀ i, Continuous (θ i)) (x : State A G)
    (R : AddressLaw A) {n : ℕ} (hn : n ≠ 0) (f : State A G →ᵇ ℝ) :
    |∫ y, chainMean θ f y ∂(avgLaw θ x R n : Measure (State A G)) -
        ∫ y, f y ∂(avgLaw θ x R n : Measure (State A G))| ≤
      ‖f‖ * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
        ∫ α, digitDist (condLaw R α j) (condLaw x.1 α j) ∂(R : Measure (ℕ → A)) + 2 * (n : ℝ)⁻¹) := by
  let Kf : State A G →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (chainMean θ f)
    (continuous_chainMean hθ f) ‖f‖ (abs_chainMean_le f.norm_coe_le_norm)
  let F (g : State A G → ℝ) (j : ℕ) : ℝ := ∫ α, g (states θ x α j) ∂(R : Measure (ℕ → A))
  have hi (g : State A G → ℝ) (j : ℕ) : Integrable (fun α ↦ g (states θ x α j)) (R : Measure (ℕ → A)) :=
    integrable_of_dependsOn R fun _ _ h ↦ congrArg g (states_dependsOn θ x j h)
  have hdist (j : ℕ) := integrable_of_dependsOn R (dependsOn_condLaw₂ x.1 R j digitDist)
  have hstep (j : ℕ) : |F (chainMean θ f) j - F f (j + 1)| ≤
      ‖f‖ * ∫ α, digitDist (condLaw R α j) (condLaw x.1 α j) ∂(R : Measure (ℕ → A)) := by
    have hd (i : A) : DependsOn (fun α ↦ f (transition θ i (states θ x α j))) (Iio j) := fun _ _ h ↦
      congrArg (fun y ↦ f (transition θ i y)) (states_dependsOn θ x j h)
    have h1 : F f (j + 1) = ∫ α, ∑ i, digitProb (condLaw R α j) i * f (transition θ i (states θ x α j))
        ∂(R : Measure (ℕ → A)) := integral_digit R (h := fun α i ↦ f (transition θ i (states θ x α j))) hd
    have h2 : DependsOn (fun α ↦ ∑ i, digitProb (condLaw R α j) i * f (transition θ i (states θ x α j)))
        (Iio j) := fun α β h ↦ Finset.sum_congr rfl fun i _ ↦ congrArg₂ (· * ·)
      (congrArg (digitProb · i) (condLaw_dependsOn R j h)) (hd i h)
    rw [h1, ← integral_sub (hi _ j) (integrable_of_dependsOn R h2), ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hdist j).const_mul _) (.of_forall fun α ↦ ?_)
    rw [chainMean, states_fst, ← Finset.sum_sub_distrib, digitDist, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← sub_mul, norm_mul, mul_comm, Real.norm_eq_abs (_ - _), abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (abs_nonneg _)
  have hF (j : ℕ) : |F f j| ≤ ‖f‖ := by
    refine (norm_integral_le_of_norm_le_const (.of_forall fun α ↦ f.norm_coe_le_norm _)).trans_eq ?_
    rw [probReal_univ, mul_one]
  have hsum : |∑ j ∈ Finset.range n, (F (chainMean θ f) j - F f j)| ≤
      ‖f‖ * ∑ j ∈ Finset.range n, ∫ α, digitDist (condLaw R α j) (condLaw x.1 α j) ∂(R : Measure (ℕ → A)) +
        ‖f‖ * 2 := by
    have h : ∑ j ∈ Finset.range n, (F (chainMean θ f) j - F f j) =
        ∑ j ∈ Finset.range n, (F (chainMean θ f) j - F f (j + 1)) + (F f n - F f 0) := by
      rw [← Finset.sum_range_sub (F f) n, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h, Finset.mul_sum]
    refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ hstep j)) ((abs_sub _ _).trans ?_))
    linarith [hF n, hF 0]
  have h1 : ∫ y, chainMean θ f y ∂(avgLaw θ x R n : Measure (State A G)) =
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, F (chainMean θ f) j := integral_avgLaw θ x R hn Kf
  rw [h1, integral_avgLaw θ x R hn, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

/-! ### The entropy -/

omit [Nonempty A] in
theorem continuous_digitEntropy : Continuous (digitEntropy (A := A)) :=
  (continuous_finsetSum _ fun i _ ↦ by
    simp only [Real.logb, ← mul_div_assoc]
    exact (Real.continuous_mul_log.comp (continuous_digitProb i)).div_const _).neg

omit [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] [Nonempty A] in
/-- The entropy `H₃` is uniformly continuous on the digit laws. -/
theorem exists_abs_digitEntropy_sub_le {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r w : AddressLaw A,
    |digitEntropy r - digitEntropy w| ≤ ε + C * digitDist r w := by
  let η (x : ℝ) : ℝ := x * Real.logb 3 x
  have hη : Continuous η := by
    simp only [η, Real.logb, ← mul_div_assoc]
    exact Real.continuous_mul_log.div_const _
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hη.continuousOn (s := Icc 0 1))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  set ε' := ε / (Fintype.card A + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (hη.continuousOn (s := Icc 0 1))) ε' hε'0
  have key (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      |η x - η y| ≤ ε' + 2 * B / δ * |x - y| := by
    rcases lt_or_ge |x - y| δ with hxy | hxy
    · exact (h x hx y hy hxy).le.trans (le_add_of_nonneg_right (by positivity))
    · have h1 : 2 * B ≤ 2 * B / δ * |x - y| := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        exact mul_le_mul_of_nonneg_left hxy (by positivity)
      have h2 := (abs_sub _ _).trans (add_le_add (hB x hx) (hB y hy))
      linarith
  refine ⟨2 * B / δ, by positivity, fun r w ↦ ?_⟩
  have h1 : digitEntropy r - digitEntropy w = ∑ i, (η (digitProb w i) - η (digitProb r i)) := by
    rw [digitEntropy, digitEntropy, Finset.sum_sub_distrib]
    ring
  rw [h1, digitDist, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
    key _ ⟨digitProb_nonneg _ _, digitProb_le_one _ _⟩ _ ⟨digitProb_nonneg _ _, digitProb_le_one _ _⟩).trans ?_)
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ (Finset.sum_le_sum fun i _ ↦ by rw [abs_sub_comm])
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hε', ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith only [hε]

/-- The mean entropy of the averaged law is the mean of `H₃(w_j)`. -/
theorem integral_digitEntropy_avgLaw (θ : A → G → G) (x : State A G) (R : AddressLaw A) {n : ℕ} (hn : n ≠ 0) :
    ∫ y, digitEntropy y.1 ∂(avgLaw θ x R n : Measure (State A G)) =
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ∫ α, digitEntropy (condLaw x.1 α j) ∂(R : Measure (ℕ → A)) := by
  let H : State A G →ᵇ ℝ := (BoundedContinuousFunction.mkOfCompact ⟨_, continuous_digitEntropy⟩).compContinuous
    ⟨Prod.fst, continuous_fst⟩
  refine (integral_avgLaw θ x R hn H).trans ?_
  simp only [← states_fst θ x]
  rfl

end ScalarMultifractal.Stationary
