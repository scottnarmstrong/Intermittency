module

public import ScalarMultifractal.Stationary.State.Address
public import Mathlib.Probability.Kernel.Invariance
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # The Markov chain of the states (Section 10b.1, Step 1)

Source: `sections/10b-heights.tex:26`. A state is a pair `(p, g)` of a law `p` on the addresses and an
environment `g` (in the application, the shells seen from a cube). The digit `i` leads to the state
`(child p i, θ i g)`, where `θ i` is continuous (the shells seen from the child `i`), and has the
probability `p([i])`. The maps `Kf` and `Φ_F(p, g) = 𝔼_p F((X_l, α_l)_{l<k})` are continuous for bounded
continuous `f` and `F`, although the transitions are only continuous where `p([i]) > 0`. -/

public section

open MeasureTheory Set PiNat Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ScalarMultifractal.Stationary

variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A] {G : Type*}

/-- The states: the law of the remaining address and the environment. -/
abbrev State (A G : Type*) [MeasurableSpace A] : Type _ := AddressLaw A × G

/-- The state after the digit `i`. -/
@[expose] noncomputable def transition (θ : A → G → G) (i : A) (x : State A G) : State A G :=
  (child x.1 i, θ i x.2)

/-- The states `X_0 = x`, `X_{n+1} = S_{α_n} X_n` along the address `α`. -/
@[expose] noncomputable def states (θ : A → G → G) (x : State A G) (α : ℕ → A) : ℕ → State A G
  | 0 => x
  | n + 1 => transition θ (α n) (states θ x α n)

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
theorem states_fst (θ : A → G → G) (x : State A G) (α : ℕ → A) (n : ℕ) :
    (states θ x α n).1 = condLaw x.1 α n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (child · (α n)) ih

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
theorem states_dependsOn (θ : A → G → G) (x : State A G) (n : ℕ) :
    DependsOn (fun α ↦ states θ x α n) (Iio n) := by
  induction n with
  | zero => exact fun _ _ _ ↦ rfl
  | succ n ih =>
    intro α β h
    change transition θ (α n) (states θ x α n) = transition θ (β n) (states θ x β n)
    rw [h n (Nat.lt_succ_self n), show states θ x α n = states θ x β n from
      ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)]

/-- `Kf(𝔰) = ∑ᵢ wᵢ(𝔰) f(Sᵢ𝔰)`. -/
@[expose] noncomputable def chainMean (θ : A → G → G) (f : State A G → ℝ) (x : State A G) : ℝ :=
  ∑ i, digitProb x.1 i * f (transition θ i x)

/-- The Markov property, in the mean. -/
theorem integral_states_succ (θ : A → G → G) (x : State A G) (n : ℕ) (f : State A G → ℝ) :
    ∫ α, f (states θ x α (n + 1)) ∂(x.1 : Measure (ℕ → A)) =
      ∫ α, chainMean θ f (states θ x α n) ∂(x.1 : Measure (ℕ → A)) := by
  refine (integral_digit x.1 (h := fun α i ↦ f (transition θ i (states θ x α n))) fun i α β h ↦
    congrArg (fun y ↦ f (transition θ i y)) (states_dependsOn θ x n h)).trans ?_
  simp only [chainMean, states_fst]

/-! ### Continuity -/

private theorem continuous_mul_of_ne_zero {X : Type*} [TopologicalSpace X] {a f : X → ℝ} {C : ℝ}
    (ha : Continuous a) (hC : ∀ x, |f x| ≤ C) (hf : ∀ x, a x ≠ 0 → ContinuousAt f x) :
    Continuous fun x ↦ a x * f x := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  by_cases hx : a x = 0
  · have h0 : Tendsto (fun y ↦ |a y| * C) (𝓝 x) (𝓝 0) := by
      simpa [hx] using (ha.abs.mul_const C).tendsto x
    rw [ContinuousAt, hx, zero_mul]
    exact squeeze_zero_norm (fun y ↦ (abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (hC y) (abs_nonneg _))) h0
  · exact ha.continuousAt.mul (hf x hx)

variable [TopologicalSpace G] {θ : A → G → G}

theorem continuousAt_transition (hθ : ∀ i, Continuous (θ i)) {x : State A G} {i : A}
    (hx : digitProb x.1 i ≠ 0) : ContinuousAt (transition θ i) x :=
  ((continuousAt_child hx).comp continuousAt_fst).prodMk ((hθ i).comp continuous_snd).continuousAt

/-- `Kf` is continuous for bounded continuous `f`. -/
theorem continuous_chainMean (hθ : ∀ i, Continuous (θ i)) (f : State A G →ᵇ ℝ) :
    Continuous (chainMean θ f) :=
  continuous_finsetSum _ fun i _ ↦
    continuous_mul_of_ne_zero ((continuous_digitProb i).comp continuous_fst)
      (fun _ ↦ f.norm_coe_le_norm _) fun _ hx ↦
        f.continuous.continuousAt.comp (continuousAt_transition hθ hx)

omit [TopologicalSpace G] in
theorem abs_chainMean_le {f : State A G → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) (x : State A G) :
    |chainMean θ f x| ≤ C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun i ↦ digitProb x.1 i * C) fun i _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, sum_digitProb, one_mul]))
  rw [abs_mul, abs_of_nonneg (digitProb_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (hf _) (digitProb_nonneg _ _)

private theorem continuousAt_states (hθ : ∀ i, Continuous (θ i)) {x : State A G} {α : ℕ → A} {n : ℕ}
    (hx : ∀ j < n, digitProb (condLaw x.1 α j) (α j) ≠ 0) : ContinuousAt (fun y ↦ states θ y α n) x := by
  induction n with
  | zero => exact continuousAt_id
  | succ n ih =>
    refine ContinuousAt.comp (g := transition θ (α n)) (continuousAt_transition hθ ?_)
      (ih fun j hj ↦ hx j (Nat.lt_succ_of_lt hj))
    rw [states_fst]
    exact hx n (Nat.lt_succ_self n)

/-- `Φ_F(𝔰) = 𝔼 F((X_l, α_l)_{l<k})`, for the chain which starts at `𝔰`, is continuous for bounded
continuous `F`. -/
theorem continuous_integral_path (hθ : ∀ i, Continuous (θ i)) (k : ℕ)
    (F : (Fin k → State A G × A) →ᵇ ℝ) :
    Continuous fun x : State A G ↦
      ∫ α, F (fun l ↦ (states θ x α l, α l)) ∂(x.1 : Measure (ℕ → A)) := by
  have hdep (x : State A G) :
      DependsOn (fun α : ℕ → A ↦ F fun l : Fin k ↦ (states θ x α l, α l)) (Iio k) := fun α β h ↦
    congrArg F (funext fun l ↦ Prod.ext
      (states_dependsOn θ x l fun i hi ↦ h i (lt_trans hi l.2)) (h l l.2))
  simp only [fun x : State A G ↦ integral_eq_sum_word x.1 (hdep x)]
  refine continuous_finsetSum _ fun v _ ↦ continuous_mul_of_ne_zero (C := ‖F‖) ?_
    (fun x ↦ F.norm_coe_le_norm _) fun x hx ↦ ?_
  · exact NNReal.continuous_coe.comp (continuous_iff_continuousAt.2 fun x ↦
      (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto tendsto_id
        (One.Pair.isClopen_cylinder (extendWord v) k)).comp continuousAt_fst)
  · rw [measureReal_cylinder_eq_prod, Finset.prod_ne_zero_iff] at hx
    refine F.continuous.continuousAt.comp (tendsto_pi_nhds.2 fun l ↦ ?_)
    exact (continuousAt_states hθ fun j hj ↦ hx j (Finset.mem_range.2 (hj.trans l.2))).prodMk
      continuousAt_const

/-! ### The kernel -/

variable [MeasurableSpace G] [BorelSpace G]

theorem measurable_transition (hθ : ∀ i, Continuous (θ i)) (i : A) : Measurable (transition θ i) :=
  ((measurable_child i).comp measurable_fst).prodMk ((hθ i).measurable.comp measurable_snd)

/-- The transition kernel `K` of the chain: the digit `i` is selected with probability `wᵢ(𝔰)`. -/
noncomputable def chainKernel (θ : A → G → G) (hθ : ∀ i, Continuous (θ i)) :
    Kernel (State A G) (State A G) where
  toFun x := ∑ i, (x.1 : Measure (ℕ → A)) (firstDigit i) • Measure.dirac (transition θ i x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
    simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.measurable_fun_sum _ fun i _ ↦ Measurable.mul ?_
      ((Measure.measurable_coe hE).comp (Measure.measurable_dirac.comp (measurable_transition hθ i)))
    exact (Measure.measurable_coe (measurableSet_firstDigit i)).comp
      (measurable_subtype_coe.comp measurable_fst)

theorem chainKernel_apply (hθ : ∀ i, Continuous (θ i)) (x : State A G) :
    chainKernel θ hθ x =
      ∑ i, (x.1 : Measure (ℕ → A)) (firstDigit i) • Measure.dirac (transition θ i x) := by
  rw [chainKernel]
  rfl

instance (hθ : ∀ i, Continuous (θ i)) : IsMarkovKernel (chainKernel (A := A) θ hθ) where
  isProbabilityMeasure x := ⟨by
    rw [chainKernel_apply, Measure.finsetSum_apply,
      ← ENNReal.toReal_eq_one_iff, ENNReal.toReal_sum fun i _ ↦ by simp]
    simpa [digitProb, measureReal_def] using sum_digitProb x.1⟩

theorem integral_chainKernel [SecondCountableTopology G] (hθ : ∀ i, Continuous (θ i)) (f : State A G →ᵇ ℝ)
    (x : State A G) : ∫ y, f y ∂(chainKernel θ hθ x) = chainMean θ f x := by
  have hf := f.continuous.measurable.stronglyMeasurable
  rw [chainKernel_apply, integral_finsetSum_measure fun i _ ↦
    (f.integrable (Measure.dirac (transition θ i x))).smul_measure (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, integral_dirac' _ _ hf, smul_eq_mul]
  rfl

/-- A law which has the same means of `f` and `Kf`, for bounded continuous `f`, is stationary. -/
theorem invariant_of_integral_eq [SecondCountableTopology G] [TopologicalSpace.PseudoMetrizableSpace G]
    (hθ : ∀ i, Continuous (θ i)) {Q : Measure (State A G)} [IsFiniteMeasure Q]
    (h : ∀ f : State A G →ᵇ ℝ, ∫ x, chainMean θ f x ∂Q = ∫ x, f x ∂Q) :
    (chainKernel θ hθ).Invariant Q := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  rw [← h f, Measure.comp_eq_comp_const_apply, Kernel.integral_comp (f.integrable _), Kernel.const_apply]
  exact integral_congr_ae (.of_forall fun x ↦ integral_chainKernel hθ f x)

end ScalarMultifractal.Stationary
