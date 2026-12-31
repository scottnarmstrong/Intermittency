module

public import ScalarMultifractal.One.Pair.States
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Stationary limits of the states (Section 14.1, Step 4)

Source: `sections/10b-heights.tex` and `sections/14b-one.tex:152`. The averages of the laws of the
states along an address have limits `Π`; the measure `Π(dp) p(dβ)` is invariant under one step
`(p, β) ↦ (p₁(β), σβ)`. The step is not continuous, but `E g(p₁) h(σβ)` is continuous in `p`: the
discontinuity at a digit of mass zero carries no mass. -/

public section

open MeasureTheory Filter Topology Set PiNat ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ScalarMultifractal.One.Pair

variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
  [BorelSpace A]

/-- One step along the address: the next state and the remaining address. -/
@[expose] noncomputable def step (x : ProbabilityMeasure (ℕ → A) × (ℕ → A)) :
    ProbabilityMeasure (ℕ → A) × (ℕ → A) := (tail x.1 1 x.2, shift 1 x.2)

theorem step_apply (p : ProbabilityMeasure (ℕ → A)) (β : ℕ → A) :
    step (p, β) = (tail p 1 β, shift 1 β) := rfl

private theorem tail_one (p : ProbabilityMeasure (ℕ → A)) (β : ℕ → A) :
    tail p 1 β = tail p 1 fun _ ↦ β 0 :=
  tail_congr p <| mem_cylinder_iff.2 fun i hi ↦ by rw [Nat.lt_one_iff.1 hi]

private theorem measurable_tail_const (n : ℕ) (α : ℕ → A) :
    Measurable fun p : ProbabilityMeasure (ℕ → A) ↦ tail p n α := by
  have hc (E : Set (ℕ → A)) (hE : MeasurableSet E) :
      Measurable fun p : ProbabilityMeasure (ℕ → A) ↦ (p : Measure (ℕ → A)) E :=
    (Measure.measurable_coe hE).comp measurable_subtype_coe
  refine Measurable.subtype_mk (h := fun p ↦ (tail p n α).2) (Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_)
  have hN : MeasurableSet {p : ProbabilityMeasure (ℕ → A) | (p : Measure (ℕ → A)) (cylinder α n) = 0} :=
    hc _ (measurableSet_cylinder α n) (measurableSet_singleton 0)
  have he : (fun p : ProbabilityMeasure (ℕ → A) ↦ (tail p n α : Measure (ℕ → A)) E) =
      fun p : ProbabilityMeasure (ℕ → A) ↦ if (p : Measure (ℕ → A)) (cylinder α n) = 0 then (p : Measure (ℕ → A)) E else
        ((p : Measure (ℕ → A)) (cylinder α n))⁻¹ *
          (p : Measure (ℕ → A)) (cylinder α n ∩ shift n ⁻¹' E) := by
    funext p
    split_ifs with h
    · rw [tail_of_eq_zero h]
    · exact tail_apply h hE
  exact he ▸ Measurable.ite hN (hc E hE) ((hc _ (measurableSet_cylinder α n)).inv.mul
    (hc _ ((measurableSet_cylinder α n).inter (measurable_shift n hE))))

theorem measurable_step : Measurable (step (A := A)) := by
  have h : Measurable fun x : ProbabilityMeasure (ℕ → A) × A ↦ tail x.1 1 fun _ ↦ x.2 :=
    measurable_from_prod_countable_left fun a ↦ measurable_tail_const 1 fun _ ↦ a
  refine Measurable.prodMk ?_ ((measurable_shift 1).comp measurable_snd)
  rw [show (fun x : ProbabilityMeasure (ℕ → A) × (ℕ → A) ↦ tail x.1 1 x.2) =
    (fun x : ProbabilityMeasure (ℕ → A) × A ↦ tail x.1 1 fun _ ↦ x.2) ∘ fun x ↦ (x.1, x.2 0) from
    funext fun x ↦ tail_one _ _]
  exact h.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))

/-- The function `1_{β₀ = i} h(σβ)`. -/
private noncomputable def digitFun (h : (ℕ → A) →ᵇ ℝ) (i : A) : (ℕ → A) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    ((cylinder (fun _ ↦ i) 1).indicator fun β ↦ h (shift 1 β))
    ((isClopen_cylinder _ _).continuous_indicator (h.continuous.comp (continuous_shift 1))) ‖h‖
    fun _ ↦ (norm_indicator_le_norm_self _ _).trans (h.norm_coe_le_norm _)

omit [Fintype A] [MeasurableSpace A] [BorelSpace A] in
private theorem digitFun_apply (h : (ℕ → A) →ᵇ ℝ) (i : A) (β : ℕ → A) :
    digitFun h i β = (cylinder (fun _ ↦ i) 1).indicator (fun β ↦ h (shift 1 β)) β := rfl

private theorem integral_digitFun {p : ProbabilityMeasure (ℕ → A)} {i : A}
    (hp : (p : Measure (ℕ → A)) (cylinder (fun _ ↦ i) 1) ≠ 0) (h : (ℕ → A) →ᵇ ℝ) :
    ∫ β, digitFun h i β ∂(p : Measure (ℕ → A)) = (p : Measure (ℕ → A)).real (cylinder (fun _ ↦ i) 1) *
      ∫ β, h β ∂(tail p 1 fun _ ↦ i : Measure (ℕ → A)) := by
  rw [tail_eq hp, integral_smul_measure, integral_map (measurable_shift 1).aemeasurable
    h.continuous.measurable.aestronglyMeasurable, smul_eq_mul, ENNReal.toReal_inv, ← mul_assoc,
    measureReal_def, mul_inv_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨hp, measure_ne_top _ _⟩), one_mul,
    ← integral_indicator (measurableSet_cylinder _ _)]
  rfl

private theorem continuous_real_cylinder (α : ℕ → A) (n : ℕ) :
    Continuous fun p : ProbabilityMeasure (ℕ → A) ↦ (p : Measure (ℕ → A)).real (cylinder α n) := by
  let f : (ℕ → A) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    ((cylinder α n).indicator fun _ ↦ (1 : ℝ))
    ((isClopen_cylinder _ _).continuous_indicator continuous_const) 1
    fun β ↦ (norm_indicator_le_norm_self _ _).trans (by simp)
  have h := ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
  refine h.congr fun p ↦ ?_
  change ∫ β, (cylinder α n).indicator (fun _ ↦ (1 : ℝ)) β ∂(p : Measure (ℕ → A)) = _
  rw [integral_indicator_const _ (measurableSet_cylinder α n), smul_eq_mul, mul_one]

/-- The next state depends continuously on the state where the digit has positive mass. -/
private theorem continuousAt_tail {p : ProbabilityMeasure (ℕ → A)} {i : A}
    (hp : (p : Measure (ℕ → A)) (cylinder (fun _ ↦ i) 1) ≠ 0) :
    ContinuousAt (fun q : ProbabilityMeasure (ℕ → A) ↦ tail q 1 fun _ ↦ i) p := by
  have hr := (continuous_real_cylinder (A := A) (fun _ ↦ i) 1).continuousAt (x := p)
  have hp' : (p : Measure (ℕ → A)).real (cylinder (fun _ ↦ i) 1) ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨hp, measure_ne_top _ _⟩
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun h ↦ ?_
  have hd := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (digitFun h i)).continuousAt (x := p)
  have hq := (hr.inv₀ hp').mul hd
  have key {q : ProbabilityMeasure (ℕ → A)}
      (hq : (q : Measure (ℕ → A)).real (cylinder (fun _ ↦ i) 1) ≠ 0) :
      ((q : Measure (ℕ → A)).real (cylinder (fun _ ↦ i) 1))⁻¹ *
        ∫ β, digitFun h i β ∂(q : Measure (ℕ → A)) =
      ∫ β, h β ∂(tail q 1 fun _ ↦ i : Measure (ℕ → A)) := by
    rw [integral_digitFun (ENNReal.toReal_ne_zero.1 hq).1, inv_mul_cancel_left₀ hq]
  rw [← key hp']
  exact hq.congr' ((hr.eventually_ne hp').mono fun q hq ↦ key hq)

/-- The mean of `g(p₁(β)) h(σβ)` under `p`, as a sum over the first digit. -/
private noncomputable def stepMean (g : ProbabilityMeasure (ℕ → A) →ᵇ ℝ) (h : (ℕ → A) →ᵇ ℝ)
    (p : ProbabilityMeasure (ℕ → A)) : ℝ :=
  ∑ i, g (tail p 1 fun _ ↦ i) * ∫ β, digitFun h i β ∂(p : Measure (ℕ → A))

private theorem abs_integral_digitFun_le (h : (ℕ → A) →ᵇ ℝ) (i : A) (p : ProbabilityMeasure (ℕ → A)) :
    |∫ β, digitFun h i β ∂(p : Measure (ℕ → A))| ≤
      ‖h‖ * (p : Measure (ℕ → A)).real (cylinder (fun _ ↦ i) 1) := by
  simp only [digitFun_apply]
  rw [integral_indicator (measurableSet_cylinder _ _), ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun β _ ↦ h.norm_coe_le_norm _

private theorem continuous_stepMean (g : ProbabilityMeasure (ℕ → A) →ᵇ ℝ) (h : (ℕ → A) →ᵇ ℝ) :
    Continuous (stepMean g h) := by
  refine continuous_finsetSum _ fun i _ ↦ continuous_iff_continuousAt.2 fun p ↦ ?_
  have hd := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (digitFun h i)).continuousAt (x := p)
  by_cases hp : (p : Measure (ℕ → A)) (cylinder (fun _ ↦ i) 1) = 0
  · have h0 : ∫ β, digitFun h i β ∂(p : Measure (ℕ → A)) = 0 := by
      have := abs_integral_digitFun_le h i p
      rwa [measureReal_def, hp, ENNReal.toReal_zero, mul_zero, abs_nonpos_iff] at this
    rw [ContinuousAt, h0, mul_zero]
    rw [ContinuousAt, h0] at hd
    refine squeeze_zero_norm (a := fun q : ProbabilityMeasure (ℕ → A) ↦ ‖g‖ * ‖∫ β, digitFun h i β ∂(q : Measure (ℕ → A))‖)
      (fun q ↦ ?_) ?_
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm _) (norm_nonneg _)
    · simpa using hd.norm.const_mul ‖g‖
  · exact (g.continuous.continuousAt.comp (continuousAt_tail hp)).mul hd

private theorem integral_step_eq (g : ProbabilityMeasure (ℕ → A) →ᵇ ℝ) (h : (ℕ → A) →ᵇ ℝ)
    (p : ProbabilityMeasure (ℕ → A)) :
    ∫ β, g (tail p 1 β) * h (shift 1 β) ∂(p : Measure (ℕ → A)) = stepMean g h p := by
  classical
  have he (β : ℕ → A) : g (tail p 1 β) * h (shift 1 β) =
      ∑ i, g (tail p 1 fun _ ↦ i) * digitFun h i β := by
    rw [Finset.sum_eq_single (β 0)]
    · rw [← tail_one, digitFun_apply, indicator_of_mem]
      exact mem_cylinder_iff.2 fun i hi ↦ by rw [Nat.lt_one_iff.1 hi]
    · intro i _ hi
      rw [digitFun_apply, indicator_of_notMem, mul_zero]
      exact fun hm ↦ hi (mem_cylinder_iff.1 hm 0 one_pos).symm
    · simp
  simp only [he]
  rw [integral_finsetSum _ fun i _ ↦ ((digitFun h i).integrable _).const_mul _]
  simp only [integral_const_mul]
  rfl

/-- The mean of `g(p) h(β)` under `p`. -/
private noncomputable def stateMean (g : ProbabilityMeasure (ℕ → A) →ᵇ ℝ) (h : (ℕ → A) →ᵇ ℝ)
    (p : ProbabilityMeasure (ℕ → A)) : ℝ := g p * ∫ β, h β ∂(p : Measure (ℕ → A))

private theorem continuous_stateMean (g : ProbabilityMeasure (ℕ → A) →ᵇ ℝ) (h : (ℕ → A) →ᵇ ℝ) :
    Continuous (stateMean g h) :=
  g.continuous.mul (ProbabilityMeasure.continuous_integral_boundedContinuousFunction h)

private theorem integrable_mul (g : ProbabilityMeasure (ℕ → A) →ᵇ ℝ) (h : (ℕ → A) →ᵇ ℝ)
    (Q : Measure (ProbabilityMeasure (ℕ → A) × (ℕ → A))) [IsFiniteMeasure Q] :
    Integrable (fun x ↦ g x.1 * h x.2) Q :=
  Integrable.of_bound ((g.continuous.measurable.comp measurable_fst).mul
    (h.continuous.measurable.comp measurable_snd)).aestronglyMeasurable (‖g‖ * ‖h‖)
    (.of_forall fun _ ↦ (norm_mul _ _).trans_le (mul_le_mul (g.norm_coe_le_norm _)
      (h.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)))

private theorem integrable_mul_step (g : ProbabilityMeasure (ℕ → A) →ᵇ ℝ) (h : (ℕ → A) →ᵇ ℝ)
    (Q : Measure (ProbabilityMeasure (ℕ → A) × (ℕ → A))) [IsFiniteMeasure Q] :
    Integrable (fun x ↦ g (step x).1 * h (step x).2) Q :=
  (integrable_mul g h (Q.map step)).comp_measurable measurable_step

private theorem integral_state_eq (g : ProbabilityMeasure (ℕ → A) →ᵇ ℝ) (h : (ℕ → A) →ᵇ ℝ)
    (p : ProbabilityMeasure (ℕ → A)) :
    ∫ β, g p * h β ∂(stateKernel A p) = stateMean g h p := integral_const_mul _ _

/-- The Markov property, for the means. -/
private theorem integral_stepMean (P : ProbabilityMeasure (ℕ → A)) (j : ℕ)
    (g : ProbabilityMeasure (ℕ → A) →ᵇ ℝ) (h : (ℕ → A) →ᵇ ℝ) :
    ∫ α, stepMean g h (tail P j α) ∂(P : Measure (ℕ → A)) =
      ∫ α, stateMean g h (tail P (j + 1) α) ∂(P : Measure (ℕ → A)) := by
  have hm (j : ℕ) : Measurable fun α ↦ (tail P j α, shift j α) :=
    (continuous_tail P j).measurable.prodMk (measurable_shift j)
  have hG : StronglyMeasurable fun x : ProbabilityMeasure (ℕ → A) × (ℕ → A) ↦ g x.1 * h x.2 :=
    ((g.continuous.measurable.comp measurable_fst).mul
      (h.continuous.measurable.comp measurable_snd)).stronglyMeasurable
  have h1 : ∫ α, stepMean g h (tail P j α) ∂(P : Measure (ℕ → A)) =
      ∫ α, g (step (tail P j α, shift j α)).1 * h (step (tail P j α, shift j α)).2
        ∂(P : Measure (ℕ → A)) := by
    rw [← integral_map (φ := fun α ↦ (tail P j α, shift j α))
      (f := fun x ↦ g (step x).1 * h (step x).2) (hm j).aemeasurable
      (hG.comp_measurable measurable_step).aestronglyMeasurable, map_tail_shift,
      Measure.integral_compProd (integrable_mul_step g h _),
      integral_map (continuous_tail P j).aemeasurable
        (Continuous.aestronglyMeasurable ?_)]
    · exact integral_congr_ae (.of_forall fun α ↦ (integral_step_eq g h _).symm)
    · exact (continuous_stepMean g h).congr fun p ↦ (integral_step_eq g h p).symm
  have h2 : ∫ α, stateMean g h (tail P (j + 1) α) ∂(P : Measure (ℕ → A)) =
      ∫ α, g (tail P (j + 1) α) * h (shift (j + 1) α) ∂(P : Measure (ℕ → A)) := by
    rw [← integral_map (φ := fun α ↦ (tail P (j + 1) α, shift (j + 1) α))
      (f := fun x ↦ g x.1 * h x.2) (hm _).aemeasurable hG.aestronglyMeasurable, map_tail_shift,
      Measure.integral_compProd (integrable_mul g h _),
      integral_map (continuous_tail P _).aemeasurable (Continuous.aestronglyMeasurable ?_)]
    · exact integral_congr_ae (.of_forall fun α ↦ (integral_state_eq g h _).symm)
    · exact (continuous_stateMean g h).congr fun p ↦ (integral_state_eq g h p).symm
  rw [h1, h2]
  refine integral_congr_ae ((ae_cylinder_ne_zero P).mono fun α hα ↦ ?_)
  have hs : step (tail P j α, shift j α) = (tail P (j + 1) α, shift (j + 1) α) :=
    Prod.ext (tail_tail (hα _)) (funext fun k ↦ by simp only [step, shift, add_assoc])
  exact congrArg (fun x : ProbabilityMeasure (ℕ → A) × (ℕ → A) ↦ g x.1 * h x.2) hs

/-- **The stationary limits.** A limit `R` of the averaged laws of the states along `n → ∞` gives a
measure `R(dp) p(dβ)` which is invariant under one step. -/
theorem measurePreserving_step {ι : Type*} {l : Filter ι} [l.NeBot] {n : ι → ℕ}
    (hn : Tendsto n l atTop) (P : ProbabilityMeasure (ℕ → A))
    {R : ProbabilityMeasure (ProbabilityMeasure (ℕ → A))}
    (hR : ∀ f : ProbabilityMeasure (ℕ → A) →ᵇ ℝ, Tendsto (fun k ↦ (n k : ℝ)⁻¹ *
      ∑ j ∈ Finset.range (n k), ∫ α, f (tail P j α) ∂(P : Measure (ℕ → A))) l
      (𝓝 (∫ p, f p ∂(R : Measure (ProbabilityMeasure (ℕ → A)))))) :
    MeasurePreserving (step (A := A))
      ((R : Measure (ProbabilityMeasure (ℕ → A))).compProd (stateKernel A))
      ((R : Measure (ProbabilityMeasure (ℕ → A))).compProd (stateKernel A)) := by
  refine ⟨measurable_step, ?_⟩
  refine Measure.ext_of_integral_mul_boundedContinuousFunction fun g h ↦ ?_
  have hG : StronglyMeasurable fun x : ProbabilityMeasure (ℕ → A) × (ℕ → A) ↦ g x.1 * h x.2 :=
    ((g.continuous.measurable.comp measurable_fst).mul
      (h.continuous.measurable.comp measurable_snd)).stronglyMeasurable
  rw [integral_map measurable_step.aemeasurable hG.aestronglyMeasurable,
    Measure.integral_compProd (integrable_mul_step g h _),
    Measure.integral_compProd (integrable_mul g h _)]
  let K : ProbabilityMeasure (ℕ → A) →ᵇ ℝ := .mkOfCompact ⟨_, continuous_stepMean g h⟩
  let T : ProbabilityMeasure (ℕ → A) →ᵇ ℝ := .mkOfCompact ⟨_, continuous_stateMean g h⟩
  have hK : ∫ p, ∫ β, g (step (p, β)).1 * h (step (p, β)).2 ∂(stateKernel A p)
      ∂(R : Measure (ProbabilityMeasure (ℕ → A))) = ∫ p, K p ∂(R : Measure _) :=
    integral_congr_ae (.of_forall fun p ↦ integral_step_eq g h p)
  have hT : ∫ p, ∫ β, g p * h β ∂(stateKernel A p) ∂(R : Measure (ProbabilityMeasure (ℕ → A))) =
      ∫ p, T p ∂(R : Measure _) :=
    integral_congr_ae (.of_forall fun p ↦ integral_state_eq g h p)
  rw [hK, hT]
  refine tendsto_nhds_unique (hR K) ?_
  have hdiff : Tendsto (fun k ↦ (n k : ℝ)⁻¹ * ((∫ α, T (tail P (n k) α) ∂(P : Measure (ℕ → A))) -
      ∫ α, T (tail P 0 α) ∂(P : Measure (ℕ → A)))) l (𝓝 0) := by
    have hb (j : ℕ) : ‖∫ α, T (tail P j α) ∂(P : Measure (ℕ → A))‖ ≤ ‖T‖ := by
      simpa using norm_integral_le_of_norm_le_const (μ := (P : Measure (ℕ → A)))
        (.of_forall fun α ↦ T.norm_coe_le_norm (tail P j α))
    refine squeeze_zero_norm (a := fun k ↦ (n k : ℝ)⁻¹ * (‖T‖ + ‖T‖)) (fun k ↦ ?_) ?_
    · rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hb _) (hb _)))
        (by positivity)
    · simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)).mul_const
        (‖T‖ + ‖T‖)
  have hsum := (hR T).add hdiff
  rw [add_zero] at hsum
  refine hsum.congr fun k ↦ ?_
  rw [← mul_add]
  congr 1
  have h1 (j : ℕ) : ∫ α, K (tail P j α) ∂(P : Measure (ℕ → A)) =
      ∫ α, T (tail P (j + 1) α) ∂(P : Measure (ℕ → A)) := integral_stepMean P j g h
  simp only [h1]
  rw [← Finset.sum_range_sub (fun j ↦ ∫ α, T (tail P j α) ∂(P : Measure (ℕ → A))),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end ScalarMultifractal.One.Pair
