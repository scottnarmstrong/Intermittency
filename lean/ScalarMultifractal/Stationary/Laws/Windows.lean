module

public import ScalarMultifractal.Stationary.Laws.Path
public import ScalarMultifractal.Stationary.State.Attainable
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Windows of the chain along a sampled address (Section 10b.1, Step 7)

Source: `sections/10b-heights.tex:44`. Let the digits of an address be sampled by a law `R`, and let the
relative entropy of the words of length `n` with respect to `x.1` be `o(n)`. By the chain rule the `k` digits
after a uniformly chosen position are distributed by the transition on average, so the averaged law of a
window of `k` states and digits converges to the law of the first `k` steps of the stationary chain. -/

public section

open MeasureTheory Set PiNat Filter Topology InformationTheory
open ScalarMultifractal.One.Pair (shift)
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ScalarMultifractal.Stationary

variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A] {G : Type*}

omit [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] [Fintype A] in
theorem states_states (θ : A → G → G) (x : State A G) (α : ℕ → A) (j l : ℕ) :
    states θ (states θ x α j) (shift j α) l = states θ x α (j + l) := by
  have h1 := iterate_pathStep θ (states θ x α j) (shift j α) l
  rw [← iterate_pathStep, ← Function.iterate_add_apply, iterate_pathStep, add_comm] at h1
  exact (congrArg Prod.fst h1).symm

omit [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] [Nonempty A] in
private theorem sum_mul_le {p : AddressLaw A} {g : A → ℝ} {C : ℝ} (hg : ∀ i, |g i| ≤ C)
    (hp : ∑ i, digitProb p i = 1) : |∑ i, digitProb p i * g i| ≤ C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun i ↦ digitProb p i * C) fun i _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, hp, one_mul]))
  rw [abs_mul, abs_of_nonneg (digitProb_nonneg p i)]
  exact mul_le_mul_of_nonneg_left (hg i) (digitProb_nonneg p i)

/-- **The digits after a position.** If a function of the state and of the next `k` digits is averaged with
the digits sampled by `R` instead of the law of the state, the error is at most the sum of the mean distances
of the `k` conditional digit laws. -/
theorem abs_integral_window_sub_le (θ : A → G → G) (x : State A G) (R : AddressLaw A) (j : ℕ) {C : ℝ}
    (k : ℕ) {u : State A G → (ℕ → A) → ℝ} (hu : ∀ y, DependsOn (u y) (Iio k)) (hC : ∀ y β, |u y β| ≤ C) :
    |∫ α, u (states θ x α j) (shift j α) ∂(R : Measure (ℕ → A)) -
        ∫ α, ∫ β, u (states θ x α j) β ∂((states θ x α j).1 : Measure (ℕ → A)) ∂(R : Measure (ℕ → A))| ≤
      C * ∑ l ∈ Finset.range k,
        ∫ α, digitDist (condLaw R α (j + l)) (condLaw x.1 α (j + l)) ∂(R : Measure (ℕ → A)) := by
  induction k generalizing u with
  | zero =>
    have h (α : ℕ → A) : ∫ β, u (states θ x α j) β ∂((states θ x α j).1 : Measure (ℕ → A)) =
        u (states θ x α j) (shift j α) := by
      have h0 (β : ℕ → A) : u (states θ x α j) β = u (states θ x α j) (shift j α) :=
        hu _ fun i hi ↦ absurd hi (Nat.not_lt_zero i)
      simp only [h0, integral_const, probReal_univ, one_smul]
    simp [h]
  | succ k ih =>
    classical
    let g (y : State A G) (β : ℕ → A) (i : A) : ℝ := u y (Function.update β k i)
    let u' (y : State A G) (β : ℕ → A) : ℝ := ∑ i, digitProb (condLaw y.1 β k) i * g y β i
    have hg (y : State A G) (i : A) : DependsOn (fun β ↦ g y β i) (Iio k) := fun β β' h ↦ hu y fun l hl ↦ by
      rcases (Nat.lt_succ_iff.1 hl).eq_or_lt with rfl | hl'
      · simp
      · simp [hl'.ne, h l hl']
    have hgu (y : State A G) (β : ℕ → A) : g y β (β k) = u y β := by
      simp only [g, Function.update_eq_self]
    have hu' (y : State A G) : DependsOn (u' y) (Iio k) := fun β β' h ↦ Finset.sum_congr rfl fun i _ ↦
      congrArg₂ (· * ·) (congrArg (digitProb · i) (condLaw_dependsOn y.1 k h)) (hg y i h)
    have hin (y : State A G) : ∫ β, u y β ∂(y.1 : Measure (ℕ → A)) = ∫ β, u' y β ∂(y.1 : Measure (ℕ → A)) := by
      rw [← integral_digit y.1 (hg y)]
      simp only [hgu]
    let h (α : ℕ → A) (i : A) : ℝ := g (states θ x α j) (shift j α) i
    have hh (i : A) : DependsOn (fun α ↦ h α i) (Iio (j + k)) := fun α α' hα ↦ by
      have h1 : states θ x α j = states θ x α' j :=
        states_dependsOn θ x j fun l hl ↦ hα l ((mem_Iio.1 hl).trans_le (Nat.le_add_right j k))
      simp only [h, h1]
      exact hg _ i fun l hl ↦ hα (j + l) (Nat.add_lt_add_left hl j)
    have hout : ∫ α, u (states θ x α j) (shift j α) ∂(R : Measure (ℕ → A)) =
        ∫ α, ∑ i, digitProb (condLaw R α (j + k)) i * h α i ∂(R : Measure (ℕ → A)) := by
      rw [← integral_digit R hh]
      exact integral_congr_ae (.of_forall fun α ↦ (hgu _ (shift j α)).symm)
    have hdu : DependsOn (fun α ↦ u' (states θ x α j) (shift j α)) (Iio (j + k)) := fun α α' hα ↦ by
      have h1 : states θ x α j = states θ x α' j :=
        states_dependsOn θ x j fun l hl ↦ hα l ((mem_Iio.1 hl).trans_le (Nat.le_add_right j k))
      simp only [h1]
      exact hu' _ fun l hl ↦ hα (j + l) (Nat.add_lt_add_left hl j)
    have hdR : DependsOn (fun α ↦ ∑ i, digitProb (condLaw R α (j + k)) i * h α i) (Iio (j + k)) :=
      fun α α' hα ↦ Finset.sum_congr rfl fun i _ ↦
        congrArg₂ (· * ·) (congrArg (digitProb · i) (condLaw_dependsOn R (j + k) hα)) (hh i hα)
    have hstep : |∫ α, u (states θ x α j) (shift j α) ∂(R : Measure (ℕ → A)) -
        ∫ α, u' (states θ x α j) (shift j α) ∂(R : Measure (ℕ → A))| ≤
        C * ∫ α, digitDist (condLaw R α (j + k)) (condLaw x.1 α (j + k)) ∂(R : Measure (ℕ → A)) := by
      rw [hout, ← integral_sub (integrable_of_dependsOn R hdR) (integrable_of_dependsOn R hdu),
        ← integral_const_mul, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ((integrable_of_dependsOn R
        (dependsOn_condLaw₂ x.1 R (j + k) digitDist)).const_mul _) (.of_forall fun α ↦ ?_)
      simp only [u', states_fst, condLaw_condLaw]
      rw [← Finset.sum_sub_distrib, digitDist, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [← sub_mul, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC _ _) (abs_nonneg _)
    have hrec := ih hu' fun y β ↦ sum_mul_le (fun i ↦ hC y _) (sum_digitProb _)
    simp only [hin]
    rw [Finset.sum_range_succ, mul_add, add_comm]
    exact (abs_sub_le _ _ _).trans (add_le_add hstep hrec)

omit [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] [Nonempty A] in
private theorem digitDist_le_two {r w : AddressLaw A} (hr : ∑ i, digitProb r i = 1)
    (hw : ∑ i, digitProb w i = 1) : digitDist r w ≤ 2 := by
  refine (Finset.sum_le_sum fun i _ ↦ (abs_sub _ _).trans_eq (congrArg₂ (· + ·)
    (abs_of_nonneg (digitProb_nonneg r i)) (abs_of_nonneg (digitProb_nonneg w i)))).trans_eq ?_
  rw [Finset.sum_add_distrib, hr, hw]
  norm_num

/-- The mean of `F` over the first `k` states and digits of the chain started at `y`. -/
@[expose] noncomputable def windowMean (θ : A → G → G) {k : ℕ} (F : (Fin k → State A G × A) → ℝ)
    (y : State A G) : ℝ := ∫ α, F (fun l ↦ (states θ y α l, α l)) ∂(y.1 : Measure (ℕ → A))

variable [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

/-- **The averaged windows converge to the stationary chain.** The windows start at all positions `j < n`;
the digits after the position `n` do not matter in the limit. -/
theorem tendsto_mean_window {θ : A → G → G} (hθ : ∀ i, Continuous (θ i)) {x : State A G}
    {Q : ProbabilityMeasure (State A G)} {R : ℕ → AddressLaw A} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hKL : Tendsto (fun m ↦ klDiv (wordLaw (R m) (φ m)) (wordLaw x.1 (φ m)) / (φ m : ℝ≥0∞)) atTop (𝓝 0))
    (hQ : Tendsto (fun m ↦ avgLaw θ x (R m) (φ m)) atTop (𝓝 Q)) (k : ℕ)
    (F : (Fin k → State A G × A) →ᵇ ℝ) :
    Tendsto (fun m ↦ (φ m : ℝ)⁻¹ * ∑ j ∈ Finset.range (φ m),
        ∫ α, F (fun l ↦ (states θ x α (j + l), α (j + l))) ∂(R m : Measure (ℕ → A))) atTop
      (𝓝 (∫ y, windowMean θ F y ∂(Q : Measure (State A G)))) := by
  have hbd (y : State A G) : ‖windowMean θ F y‖ ≤ ‖F‖ := by
    refine (norm_integral_le_of_norm_le_const (.of_forall fun α ↦ F.norm_coe_le_norm _)).trans_eq ?_
    rw [probReal_univ, mul_one]
  let Φ : State A G →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (windowMean θ F)
    (continuous_integral_path hθ k F) ‖F‖ hbd
  have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hQ Φ
  let D (m i : ℕ) : ℝ := ∫ α, digitDist (condLaw (R m) α i) (condLaw x.1 α i) ∂(R m : Measure (ℕ → A))
  have hD0 (m i : ℕ) : 0 ≤ D m i := integral_nonneg fun α ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hD2 (m i : ℕ) : D m i ≤ 2 := by
    refine (integral_mono (integrable_of_dependsOn (R m) (dependsOn_condLaw₂ x.1 (R m) i digitDist))
      (integrable_const 2) fun α ↦ digitDist_le_two (sum_digitProb _) (sum_digitProb _)).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  have hDl (m n l : ℕ) : ∑ j ∈ Finset.range n, D m (j + l) ≤ ∑ j ∈ Finset.range n, D m j + 2 * l := by
    induction l with
    | zero => simp
    | succ l ih =>
      have h := Finset.sum_range_succ (fun j ↦ D m (j + l)) n
      rw [Finset.sum_range_succ'] at h
      have h' : ∑ j ∈ Finset.range n, D m (j + (l + 1)) = ∑ j ∈ Finset.range n, D m (j + 1 + l) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [add_right_comm, add_assoc]
      push_cast
      linarith [hD0 m (0 + l), hD2 m (n + l)]
  have herr : Tendsto (fun m ↦ ‖F‖ * (k * ((φ m : ℝ)⁻¹ * ∑ j ∈ Finset.range (φ m), D m j) +
      2 * k * k * (φ m : ℝ)⁻¹)) atTop (𝓝 0) := by
    have h2 := tendsto_mean_digitDist (P := x.1) hφ hKL
    have h3 : Tendsto (fun m ↦ (φ m : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hφ)
    simpa using ((h2.const_mul (k : ℝ)).add (h3.const_mul (2 * (k : ℝ) * k))).const_mul ‖F‖
  refine tendsto_of_tendsto_of_dist h1 (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ herr)
  filter_upwards [hφ.eventually_ne_atTop 0] with m hm
  have hu (y : State A G) : DependsOn (fun β : ℕ → A ↦ F fun l : Fin k ↦ (states θ y β l, β l)) (Iio k) :=
    fun β β' h ↦ congrArg F (funext fun l ↦ Prod.ext
      (states_dependsOn θ y l fun i hi ↦ h i ((mem_Iio.1 hi).trans l.2)) (h l l.2))
  have hj (j : ℕ) : |∫ α, windowMean θ F (states θ x α j) ∂(R m : Measure (ℕ → A)) -
      ∫ α, F (fun l ↦ (states θ x α (j + l), α (j + l))) ∂(R m : Measure (ℕ → A))| ≤
      ‖F‖ * ∑ l ∈ Finset.range k, D m (j + l) := by
    have h := abs_integral_window_sub_le θ x (R m) j k hu fun y β ↦ F.norm_coe_le_norm _
    simp only [states_states] at h
    rw [abs_sub_comm]
    exact h
  have h4 : ∫ y, Φ y ∂(avgLaw θ x (R m) (φ m) : Measure (State A G)) =
      (φ m : ℝ)⁻¹ * ∑ j ∈ Finset.range (φ m), ∫ α, windowMean θ F (states θ x α j) ∂(R m : Measure (ℕ → A)) :=
    integral_avgLaw θ x (R m) hm Φ
  rw [h4, Real.dist_eq, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  have h5 : ∑ j ∈ Finset.range (φ m), ∑ l ∈ Finset.range k, D m (j + l) ≤
      k * ∑ j ∈ Finset.range (φ m), D m j + 2 * k * k := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ (∑ j ∈ Finset.range (φ m), D m j + 2 * k) fun l hl ↦
      (hDl m _ l).trans ?_).trans_eq ?_
    · have : (l : ℝ) ≤ k := Nat.cast_le.2 (Finset.mem_range.1 hl).le
      linarith
    · rw [Finset.card_range, nsmul_eq_mul]
      ring
  refine (mul_le_mul_of_nonneg_left (((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ ↦ hj j)).trans_eq (Finset.mul_sum _ _ _).symm) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (norm_nonneg F)) (by positivity)).trans_eq ?_
  ring

/-- The law of the first `k` states and digits of the chain with the initial law `Q`. -/
@[expose] noncomputable def windowLaw (θ : A → G → G) (Q : Measure (State A G)) (k : ℕ) :
    Measure (Fin k → State A G × A) := (pathLaw Q).map fun y l ↦ (states θ y.1 y.2 l, y.2 l)

omit [SecondCountableTopology G] in
theorem measurable_window {θ : A → G → G} (hθ : ∀ i, Continuous (θ i)) (k : ℕ) :
    Measurable fun (y : State A G × (ℕ → A)) (l : Fin k) ↦ (states θ y.1 y.2 l, y.2 l) := by
  refine measurable_pi_iff.2 fun l ↦ Measurable.prodMk ?_ ((measurable_pi_apply _).comp measurable_snd)
  have h : (fun y : State A G × (ℕ → A) ↦ states θ y.1 y.2 l) = fun y ↦ ((pathStep θ)^[l] y).1 :=
    funext fun y ↦ (congrArg Prod.fst (iterate_pathStep θ y.1 y.2 l)).symm
  rw [h]
  exact measurable_fst.comp ((measurable_pathStep hθ).iterate l)

omit [SecondCountableTopology G] in
theorem isProbabilityMeasure_windowLaw {θ : A → G → G} (hθ : ∀ i, Continuous (θ i)) (Q : Measure (State A G))
    [IsProbabilityMeasure Q] (k : ℕ) : IsProbabilityMeasure (windowLaw θ Q k) := by
  have : IsProbabilityMeasure (pathLaw Q) := by
    unfold pathLaw
    infer_instance
  exact (Measure.isProbabilityMeasure_map_iff (measurable_window hθ k).aemeasurable).2 this

theorem integral_windowLaw {θ : A → G → G} (hθ : ∀ i, Continuous (θ i)) (Q : Measure (State A G))
    [IsProbabilityMeasure Q] {k : ℕ} (F : (Fin k → State A G × A) →ᵇ ℝ) :
    ∫ p, F p ∂windowLaw θ Q k = ∫ y, windowMean θ F y ∂Q := by
  have : IsProbabilityMeasure (pathLaw Q) := by
    unfold pathLaw
    infer_instance
  have : SecondCountableTopology A := inferInstance
  have : OpensMeasurableSpace (State A G) := inferInstance
  have : OpensMeasurableSpace (State A G × A) := inferInstance
  have hm := measurable_window hθ k
  have hF := F.continuous.measurable
  rw [windowLaw, integral_map hm.aemeasurable hF.aestronglyMeasurable]
  have hi : Integrable (fun y : State A G × (ℕ → A) ↦ F fun l : Fin k ↦ (states θ y.1 y.2 l, y.2 l)) (pathLaw Q) :=
    .of_bound (hF.comp hm).aestronglyMeasurable ‖F‖ (.of_forall fun y ↦ F.norm_coe_le_norm _)
  refine (Measure.integral_compProd hi).trans (integral_congr_ae (.of_forall fun y ↦ ?_))
  simp only [addressKernel_apply]
  rfl

end ScalarMultifractal.Stationary
