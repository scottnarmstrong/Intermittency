module

public import ScalarMultifractal.One.Pair.States
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Laws of addresses and their conditional laws (Section 10b.1, Step 1)

Source: `sections/10b-heights.tex:26`. Let `A` be a finite alphabet and `p` a law on the addresses
`ℕ → A`. `child p i` is the law of the remaining address given the first digit `i`; the mass
`p([i] ∩ σ⁻¹E)` is `p([i]) (child p i)(E)`. By iteration `condLaw p α n` is the law of the remaining
address after the digits `α₀, …, α_{n-1}`, and the digit `α_n` has, given the first `n` digits, the
conditional law of the first digit under `condLaw p α n`. -/

public section

open MeasureTheory Set PiNat Filter Topology
open ScalarMultifractal.One.Pair (shift continuous_shift measurable_shift isClopen_cylinder measurableSet_cylinder)
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ScalarMultifractal.Stationary

variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
  [BorelSpace A]

/-- The laws on the addresses `ℕ → A`. -/
abbrev AddressLaw (A : Type*) [MeasurableSpace A] : Type _ := ProbabilityMeasure (ℕ → A)

/-- The laws on a compact metrizable space form a Polish space. -/
instance polishSpace_laws {E : Type*} [TopologicalSpace E] [CompactSpace E] [TopologicalSpace.MetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] : PolishSpace (ProbabilityMeasure E) := by
  let := TopologicalSpace.metrizableSpaceMetric E
  let := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure E)
  infer_instance

/-- The addresses with the first digit `i`. -/
@[expose] def firstDigit (i : A) : Set (ℕ → A) := {α | α 0 = i}

omit [Fintype A] [MeasurableSpace A] [BorelSpace A] in
theorem isClopen_firstDigit (i : A) : IsClopen (firstDigit i) :=
  (isClopen_discrete {i}).preimage (continuous_apply 0)

theorem measurableSet_firstDigit (i : A) : MeasurableSet (firstDigit i) :=
  (isClopen_firstDigit i).isOpen.measurableSet

variable [Nonempty A]

/-- The mass of the first digit `i` and of a set of remaining addresses. -/
private noncomputable def childMass (p : AddressLaw A) (i : A) : FiniteMeasure (ℕ → A) :=
  (p.toFiniteMeasure.restrict (firstDigit i)).map (shift 1)

/-- The law of the remaining address given the first digit `i` (a fixed law if `p([i]) = 0`). -/
noncomputable def child (p : AddressLaw A) (i : A) : AddressLaw A := (childMass p i).normalize

omit [Nonempty A] in
private theorem childMass_apply (p : AddressLaw A) (i : A) {E : Set (ℕ → A)} (hE : MeasurableSet E) :
    (childMass p i : Measure (ℕ → A)) E = (p : Measure (ℕ → A)) (firstDigit i ∩ shift 1 ⁻¹' E) := by
  rw [childMass, FiniteMeasure.toMeasure_map, Measure.map_apply (measurable_shift 1) hE,
    FiniteMeasure.restrict_measure_eq, Measure.restrict_apply (measurable_shift 1 hE), inter_comm]
  rfl

omit [Nonempty A] in
private theorem coe_mass_childMass (p : AddressLaw A) (i : A) :
    ((childMass p i).mass : ℝ≥0∞) = (p : Measure (ℕ → A)) (firstDigit i) := by
  rw [FiniteMeasure.ennreal_mass, childMass_apply p i .univ, preimage_univ, inter_univ]

/-- **The first digit and the remaining address.** -/
theorem measure_firstDigit_inter (p : AddressLaw A) (i : A) {E : Set (ℕ → A)} (hE : MeasurableSet E) :
    (p : Measure (ℕ → A)) (firstDigit i ∩ shift 1 ⁻¹' E) =
      (p : Measure (ℕ → A)) (firstDigit i) * (child p i : Measure (ℕ → A)) E := by
  rw [← childMass_apply p i hE, ← coe_mass_childMass]
  conv_lhs => rw [(childMass p i).self_eq_mass_smul_normalize]
  rfl

/-- The probability of the first digit `i`. -/
@[expose] noncomputable def digitProb (p : AddressLaw A) (i : A) : ℝ :=
  (p : Measure (ℕ → A)).real (firstDigit i)

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] [Nonempty A] in
theorem digitProb_nonneg (p : AddressLaw A) (i : A) : 0 ≤ digitProb p i := measureReal_nonneg

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] [Nonempty A] in
theorem digitProb_le_one (p : AddressLaw A) (i : A) : digitProb p i ≤ 1 := measureReal_le_one

omit [Nonempty A] in
theorem sum_digitProb (p : AddressLaw A) : ∑ i, digitProb p i = 1 := by
  rw [← probReal_univ (μ := (p : Measure (ℕ → A))), show (univ : Set (ℕ → A)) = ⋃ i, firstDigit i by
    ext α; simp [firstDigit]]
  refine (measureReal_iUnion_fintype (fun i j hij ↦ ?_) measurableSet_firstDigit).symm
  exact Set.disjoint_left.2 fun α (h : α 0 = i) (h' : α 0 = j) ↦ hij (h.symm.trans h')

/-! ### Continuity -/

omit [Nonempty A] in
theorem continuous_digitProb (i : A) : Continuous fun p : AddressLaw A ↦ digitProb p i :=
  NNReal.continuous_coe.comp (continuous_iff_continuousAt.2 fun _ ↦
    ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto tendsto_id (isClopen_firstDigit i))

omit [Nonempty A] in
private theorem continuous_childMass (i : A) : Continuous fun p : AddressLaw A ↦ childMass p i := by
  refine FiniteMeasure.continuous_iff_forall_continuous_integral.2 fun f ↦ ?_
  let g : (ℕ → A) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    ((firstDigit i).indicator fun α ↦ f (shift 1 α))
    ((isClopen_firstDigit i).continuous_indicator (f.continuous.comp (continuous_shift 1))) ‖f‖
    fun _ ↦ (norm_indicator_le_norm_self _ _).trans (f.norm_coe_le_norm _)
  refine (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).congr fun p ↦ ?_
  rw [childMass, FiniteMeasure.toMeasure_map, integral_map (measurable_shift 1).aemeasurable
    f.continuous.aestronglyMeasurable, FiniteMeasure.restrict_measure_eq]
  exact integral_indicator (measurableSet_firstDigit i)

omit [Nonempty A] in
private theorem childMass_eq_zero_iff {p : AddressLaw A} {i : A} : childMass p i = 0 ↔ digitProb p i = 0 := by
  rw [← FiniteMeasure.mass_zero_iff, digitProb, measureReal_eq_zero_iff, ← coe_mass_childMass,
    ENNReal.coe_eq_zero]

/-- The conditional law depends continuously on the law where the digit has positive mass. -/
theorem continuousAt_child {p : AddressLaw A} {i : A} (hp : digitProb p i ≠ 0) :
    ContinuousAt (fun q : AddressLaw A ↦ child q i) p :=
  FiniteMeasure.tendsto_normalize_of_tendsto ((continuous_childMass i).tendsto p)
    (mt childMass_eq_zero_iff.1 hp)

theorem measurable_child (i : A) : Measurable fun p : AddressLaw A ↦ child p i := by
  classical
  let s : Set (AddressLaw A) := {p | digitProb p i ≠ 0}
  have hs : IsOpen s := isOpen_ne.preimage (continuous_digitProb i)
  have h := ContinuousOn.measurable_piecewise (s := s) (f := fun p : AddressLaw A ↦ child p i)
    (g := fun _ ↦ (0 : FiniteMeasure (ℕ → A)).normalize)
    (fun p hp ↦ (continuousAt_child hp).continuousWithinAt) continuousOn_const hs.measurableSet
  convert h with p
  by_cases hp : p ∈ s
  · rw [piecewise_eq_of_mem _ _ _ hp]
  · rw [piecewise_eq_of_notMem _ _ _ hp, child, childMass_eq_zero_iff.2 (not_not.1 hp)]

/-! ### The conditional laws -/

/-- The law of the remaining address after the first `n` digits of `α`. -/
@[expose] noncomputable def condLaw (p : AddressLaw A) (α : ℕ → A) : ℕ → AddressLaw A
  | 0 => p
  | n + 1 => child (condLaw p α n) (α n)

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
theorem condLaw_dependsOn (p : AddressLaw A) (n : ℕ) : DependsOn (fun α ↦ condLaw p α n) (Iio n) := by
  induction n with
  | zero => exact fun _ _ _ ↦ rfl
  | succ n ih =>
    intro α β h
    change child (condLaw p α n) (α n) = child (condLaw p β n) (β n)
    rw [h n (Nat.lt_succ_self n), show condLaw p α n = condLaw p β n from
      ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)]

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
  [Nonempty A] in
theorem cylinder_succ_eq (α : ℕ → A) (n : ℕ) :
    cylinder α (n + 1) = cylinder α n ∩ shift n ⁻¹' firstDigit (α n) := by
  ext β
  simp only [mem_cylinder_iff, mem_inter_iff, mem_preimage, firstDigit, mem_ofPred_eq, shift, add_zero]
  exact Nat.forall_lt_succ_right

/-- **The conditional laws.** The mass of the cylinder of `α₀, …, α_{n-1}` and of a set of remaining
addresses. -/
theorem measure_cylinder_inter (p : AddressLaw A) (α : ℕ → A) (n : ℕ) {E : Set (ℕ → A)}
    (hE : MeasurableSet E) :
    (p : Measure (ℕ → A)) (cylinder α n ∩ shift n ⁻¹' E) =
      (p : Measure (ℕ → A)) (cylinder α n) * (condLaw p α n : Measure (ℕ → A)) E := by
  induction n generalizing E with
  | zero =>
    rw [cylinder_zero, univ_inter, measure_univ, one_mul,
      show shift 0 = (id : (ℕ → A) → ℕ → A) from funext fun α ↦ funext fun k ↦ congrArg α (zero_add k)]
    rfl
  | succ n ih =>
    have h (E : Set (ℕ → A)) : cylinder α (n + 1) ∩ shift (n + 1) ⁻¹' E =
        cylinder α n ∩ shift n ⁻¹' (firstDigit (α n) ∩ shift 1 ⁻¹' E) := by
      have e (β : ℕ → A) : shift 1 (shift n β) = shift (n + 1) β :=
        funext fun k ↦ congrArg β (by lia)
      rw [cylinder_succ_eq, inter_assoc, preimage_inter]
      ext β
      simp only [mem_inter_iff, mem_preimage, e]
    rw [h, ih ((measurableSet_firstDigit _).inter (measurable_shift 1 hE)),
      measure_firstDigit_inter _ _ hE, ← mul_assoc, cylinder_succ_eq, ih (measurableSet_firstDigit _)]
    rfl

/-- On the cylinders of positive mass the conditional laws are the states of Section 14.1. -/
theorem condLaw_eq_tail (p : AddressLaw A) {α : ℕ → A} {n : ℕ} (h : (p : Measure (ℕ → A)) (cylinder α n) ≠ 0) :
    condLaw p α n = One.Pair.tail p n α := by
  refine Subtype.ext (Measure.ext fun E hE ↦ ?_)
  change (condLaw p α n : Measure (ℕ → A)) E = (One.Pair.tail p n α : Measure (ℕ → A)) E
  rw [One.Pair.tail_apply h hE, measure_cylinder_inter p α n hE, ← mul_assoc,
    ENNReal.inv_mul_cancel h (measure_ne_top _ _), one_mul]

theorem measureReal_cylinder_succ (p : AddressLaw A) (α : ℕ → A) (n : ℕ) :
    (p : Measure (ℕ → A)).real (cylinder α (n + 1)) =
      (p : Measure (ℕ → A)).real (cylinder α n) * digitProb (condLaw p α n) (α n) := by
  rw [cylinder_succ_eq, measureReal_def, measure_cylinder_inter p α n (measurableSet_firstDigit _),
    ENNReal.toReal_mul]
  rfl

/-- The mass of a cylinder is the product of the conditional laws of its digits. -/
theorem measureReal_cylinder_eq_prod (p : AddressLaw A) (α : ℕ → A) (n : ℕ) :
    (p : Measure (ℕ → A)).real (cylinder α n) = ∏ j ∈ Finset.range n, digitProb (condLaw p α j) (α j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [measureReal_cylinder_succ, ih, Finset.prod_range_succ]

/-! ### Functions of the first `n` digits -/

section DependsOn

variable {E : Type*} {f : (ℕ → A) → E} {n : ℕ}

omit [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] in
theorem finite_range_of_dependsOn (hf : DependsOn f (Iio n)) : (range f).Finite := by
  have : Nonempty E := ⟨f fun _ ↦ Classical.arbitrary A⟩
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.1 hf
  exact (finite_range g).subset (range_comp_subset_range _ g)

omit [Fintype A] [MeasurableSpace A] [BorelSpace A] [Nonempty A] in
theorem continuous_of_dependsOn [TopologicalSpace E] (hf : DependsOn f (Iio n)) : Continuous f :=
  continuous_iff_continuousAt.2 fun α ↦ (continuousAt_const (y := f α)).congr <| by
    filter_upwards [(isOpen_cylinder _ α n).mem_nhds (self_mem_cylinder α n)] with β hβ
    exact hf fun i hi ↦ (hβ i hi).symm

/-- A function of the digits `α₀, …, α_n` is measurable for the `σ`-algebra of these digits. -/
theorem measurable_piLE_of_dependsOn [MeasurableSpace E] (hf : DependsOn f (Iio (n + 1))) :
    Measurable[Filtration.piLE (X := fun _ : ℕ ↦ A) n] f := by
  have hf' : DependsOn f (Iic n) := hf.mono fun i hi ↦ Nat.lt_succ_iff.1 hi
  have : Nonempty E := ⟨f fun _ ↦ Classical.arbitrary A⟩
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.1 hf'
  exact (measurable_of_countable g).comp (comap_measurable _)

theorem integrable_of_dependsOn (p : AddressLaw A) {f : (ℕ → A) → ℝ} (hf : DependsOn f (Iio n)) :
    Integrable f (p : Measure (ℕ → A)) := by
  obtain ⟨C, hC⟩ := (finite_range_of_dependsOn hf).isBounded.exists_norm_le
  exact Integrable.of_bound (continuous_of_dependsOn hf).aestronglyMeasurable C
    (.of_forall fun α ↦ hC _ (mem_range_self α))

/-- An address which begins with the word `v`. -/
@[expose] noncomputable def extendWord (v : Fin n → A) : ℕ → A :=
  fun j ↦ if h : j < n then v ⟨j, h⟩ else Classical.arbitrary A

/-- An integral is the sum of the integrals over the cylinders of the words of length `n`. -/
theorem integral_eq_sum_cylinder (p : AddressLaw A) (n : ℕ) {f : (ℕ → A) → ℝ}
    (hf : Integrable f (p : Measure (ℕ → A))) :
    ∫ α, f α ∂(p : Measure (ℕ → A)) =
      ∑ v : Fin n → A, ∫ α in cylinder (extendWord v) n, f α ∂(p : Measure (ℕ → A)) := by
  have hU : (univ : Set (ℕ → A)) = ⋃ v : Fin n → A, cylinder (extendWord v) n :=
    (eq_univ_of_forall fun α ↦ mem_iUnion.2 ⟨fun i ↦ α i, mem_cylinder_iff.2 fun i hi ↦ by
      simp [extendWord, hi]⟩).symm
  rw [← setIntegral_univ, hU]
  refine integral_iUnion_fintype (fun v ↦ measurableSet_cylinder _ n) (fun v w hvw ↦ ?_)
    fun v ↦ hf.integrableOn
  refine Set.disjoint_left.2 fun α hv hw ↦ hvw (funext fun i ↦ ?_)
  have h := (hv i i.2).symm.trans (hw i i.2)
  simpa [extendWord] using h

/-- The integral of a function of the first `n` digits. -/
theorem integral_eq_sum_word (p : AddressLaw A) {f : (ℕ → A) → ℝ} (hf : DependsOn f (Iio n)) :
    ∫ α, f α ∂(p : Measure (ℕ → A)) = ∑ v : Fin n → A,
      (p : Measure (ℕ → A)).real (cylinder (extendWord v) n) * f (extendWord v) := by
  rw [integral_eq_sum_cylinder p n (integrable_of_dependsOn p hf)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [setIntegral_congr_fun (measurableSet_cylinder _ n) fun β hβ ↦
    hf (x := β) (y := extendWord v) hβ, setIntegral_const, smul_eq_mul]

/-- **The conditional law of a digit.** Given the first `n` digits, the digit `α_n` has the law of the
first digit under `condLaw p α n`. -/
theorem integral_digit (p : AddressLaw A) {h : (ℕ → A) → A → ℝ}
    (hh : ∀ i, DependsOn (fun α ↦ h α i) (Iio n)) :
    ∫ α, h α (α n) ∂(p : Measure (ℕ → A)) =
      ∫ α, ∑ i, digitProb (condLaw p α n) i * h α i ∂(p : Measure (ℕ → A)) := by
  classical
  have h1 : DependsOn (fun α ↦ h α (α n)) (Iio (n + 1)) := fun α β hαβ ↦ by
    change h α (α n) = h β (β n)
    rw [hαβ n (Nat.lt_succ_self n)]
    exact hh _ fun i hi ↦ hαβ i (Nat.lt_succ_of_lt hi)
  have h2 : DependsOn (fun α ↦ ∑ i, digitProb (condLaw p α n) i * h α i) (Iio n) := fun α β hαβ ↦
    Finset.sum_congr rfl fun i _ ↦ by
      rw [show condLaw p α n = condLaw p β n from condLaw_dependsOn p n hαβ,
        show h α i = h β i from hh i hαβ]
  rw [integral_eq_sum_cylinder p n (integrable_of_dependsOn p h1), integral_eq_sum_word p h2]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hm := measurableSet_cylinder (extendWord v) n
  have h3 : ∀ β ∈ cylinder (extendWord v) n, h β (β n) =
      ∑ i, (shift n ⁻¹' firstDigit i).indicator (fun _ ↦ h (extendWord v) i) β := fun β hβ ↦ by
    rw [Finset.sum_eq_single (β n), indicator_of_mem]
    · exact hh _ hβ
    · exact congrArg β (add_zero n)
    · exact fun i _ hi ↦ indicator_of_notMem (fun h' ↦ hi (h'.symm.trans (congrArg β (add_zero n)))) _
    · simp
  have hd (i : A) : MeasurableSet (shift n ⁻¹' firstDigit i) :=
    measurable_shift n (measurableSet_firstDigit i)
  rw [setIntegral_congr_fun hm h3, integral_finsetSum _ fun i _ ↦ (integrable_const _).indicator (hd i),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [setIntegral_indicator (hd i), setIntegral_const, smul_eq_mul, measureReal_def,
    measure_cylinder_inter p _ n (measurableSet_firstDigit i), ENNReal.toReal_mul, mul_assoc]
  rfl

end DependsOn

end ScalarMultifractal.Stationary
