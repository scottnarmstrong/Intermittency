module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The states along an address (Section 14.1, Step 4)

Source: `sections/10b-heights.tex:13-15` and `sections/14b-one.tex:152`. For a law `p` of the addresses
`ℕ → A`, `A` finite, the state at the cylinder of length `n` of `α` is the law of the remaining address
under `p` conditioned on the cylinder. In Step 4 only the first component of the states of
Proposition 10b.1 matters, so the shells are left out. -/

public section

open MeasureTheory Filter Topology Set PiNat
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ScalarMultifractal.One.Pair

/-- The Giry `σ`-algebra on the laws on a compact metrizable space is the Borel `σ`-algebra. -/
instance borelSpace_probabilityMeasure {E : Type*} [TopologicalSpace E] [CompactSpace E]
    [TopologicalSpace.MetrizableSpace E] [MeasurableSpace E] [BorelSpace E] :
    BorelSpace (ProbabilityMeasure E) := by
  let := TopologicalSpace.metrizableSpaceMetric E
  have : SecondCountableTopology (ProbabilityMeasure E) := by
    let := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure E)
    infer_instance
  let s : Set (Set (ProbabilityMeasure E)) := {V | ∃ (f : E →ᵇ ℝ≥0) (U : Set ℝ≥0∞), IsOpen U ∧
    V = (fun p : ProbabilityMeasure E ↦ ∫⁻ x, f x ∂(p : Measure E)) ⁻¹' U}
  have hs : (inferInstance : TopologicalSpace (ProbabilityMeasure E)) = .generateFrom s := by
    refine le_antisymm (le_generateFrom ?_) (continuous_id_iff_le.1 ?_)
    · rintro _ ⟨f, U, hU, rfl⟩
      exact hU.preimage (ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction f)
    · let : TopologicalSpace (ProbabilityMeasure E) := .generateFrom s
      refine ProbabilityMeasure.continuous_iff_forall_continuous_lintegral.2 fun f ↦ ⟨fun U hU ↦ ?_⟩
      exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨f, U, hU, rfl⟩
  refine ⟨le_antisymm ?_ ?_⟩
  · have h : Measurable[borel _, inferInstance] fun p : ProbabilityMeasure E ↦ (p : Measure E) := by
      let : MeasurableSpace (ProbabilityMeasure E) := borel _
      have : BorelSpace (ProbabilityMeasure E) := ⟨rfl⟩
      refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
        (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed fun F hF ↦ ?_
      exact measurable_of_tendsto_metrizable
        (fun n ↦ (ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction _).measurable)
        (tendsto_pi_nhds.2 fun p ↦ HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (p : Measure E))
    exact fun t ht ↦ h.subtype_mk (h := fun p ↦ p.2) ht
  · rw [borel_eq_generateFrom_of_subbasis hs]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨f, U, hU, rfl⟩
    exact (Measure.measurable_lintegral (by fun_prop : Measurable fun x ↦ (f x : ℝ≥0∞))).comp
      measurable_subtype_coe hU.measurableSet

variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
  [BorelSpace A]

/-- The address without its first `n` digits. -/
@[expose] def shift (n : ℕ) (α : ℕ → A) : ℕ → A := fun k ↦ α (n + k)

omit [Fintype A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] in
theorem continuous_shift (n : ℕ) : Continuous (shift (A := A) n) :=
  continuous_pi fun _ ↦ continuous_apply _

theorem measurable_shift (n : ℕ) : Measurable (shift (A := A) n) :=
  (continuous_shift n).measurable

omit [Fintype A] [MeasurableSpace A] [BorelSpace A] in
theorem isClopen_cylinder (α : ℕ → A) (n : ℕ) : IsClopen (cylinder α n) := by
  rw [cylinder_eq_pi]
  exact ⟨isClosed_set_pi fun _ _ ↦ isClosed_discrete _,
    isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ isOpen_discrete _⟩

theorem measurableSet_cylinder (α : ℕ → A) (n : ℕ) : MeasurableSet (cylinder α n) :=
  (isClopen_cylinder α n).isOpen.measurableSet

/-- The law of the remaining address, conditioned on a cylinder of positive mass. -/
private noncomputable def condTail (p : ProbabilityMeasure (ℕ → A)) (n : ℕ) (α : ℕ → A)
    (h : (p : Measure (ℕ → A)) (cylinder α n) ≠ 0) : ProbabilityMeasure (ℕ → A) :=
  ⟨((p : Measure (ℕ → A)) (cylinder α n))⁻¹ •
    ((p : Measure (ℕ → A)).restrict (cylinder α n)).map (shift n), ⟨by
      rw [Measure.smul_apply, Measure.map_apply (measurable_shift n) .univ, preimage_univ,
        Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel h (measure_ne_top _ _)]⟩⟩

open Classical in
/-- The state at the cylinder of length `n` of `α`: the law of the remaining address under `p`
conditioned on the cylinder (`p` itself if the cylinder is null). -/
noncomputable def tail (p : ProbabilityMeasure (ℕ → A)) (n : ℕ) (α : ℕ → A) :
    ProbabilityMeasure (ℕ → A) :=
  if h : (p : Measure (ℕ → A)) (cylinder α n) ≠ 0 then condTail p n α h else p

theorem tail_eq {p : ProbabilityMeasure (ℕ → A)} {n : ℕ} {α : ℕ → A}
    (h : (p : Measure (ℕ → A)) (cylinder α n) ≠ 0) :
    (tail p n α : Measure (ℕ → A)) = ((p : Measure (ℕ → A)) (cylinder α n))⁻¹ •
      ((p : Measure (ℕ → A)).restrict (cylinder α n)).map (shift n) := by
  have : tail p n α = condTail p n α h := by
    unfold tail
    exact dite_eq_left h
  rw [this]
  rfl

theorem tail_of_eq_zero {p : ProbabilityMeasure (ℕ → A)} {n : ℕ} {α : ℕ → A}
    (h : (p : Measure (ℕ → A)) (cylinder α n) = 0) : tail p n α = p := by
  unfold tail
  exact dite_eq_right (not_not.2 h)

theorem tail_apply {p : ProbabilityMeasure (ℕ → A)} {n : ℕ} {α : ℕ → A}
    (h : (p : Measure (ℕ → A)) (cylinder α n) ≠ 0) {E : Set (ℕ → A)} (hE : MeasurableSet E) :
    (tail p n α : Measure (ℕ → A)) E = ((p : Measure (ℕ → A)) (cylinder α n))⁻¹ *
      (p : Measure (ℕ → A)) (cylinder α n ∩ shift n ⁻¹' E) := by
  rw [tail_eq h, Measure.smul_apply, Measure.map_apply (measurable_shift n) hE,
    Measure.restrict_apply (measurable_shift n hE), inter_comm, smul_eq_mul]

theorem tail_congr (p : ProbabilityMeasure (ℕ → A)) {n : ℕ} {α β : ℕ → A} (h : β ∈ cylinder α n) :
    tail p n β = tail p n α := by
  have h' := mem_cylinder_iff_eq.1 h
  by_cases h0 : (p : Measure (ℕ → A)) (cylinder α n) = 0
  · unfold tail
    rw [dite_eq_right (not_not.2 h0), dite_eq_right (not_not.2 (h' ▸ h0))]
  · exact Subtype.ext ((tail_eq (h' ▸ h0)).trans ((by rw [h'] : _ = _).trans (tail_eq h0).symm))

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] in
theorem cylinder_inter_shift (α : ℕ → A) (n m : ℕ) :
    cylinder α n ∩ shift n ⁻¹' cylinder (shift n α) m = cylinder α (n + m) := by
  ext β
  simp only [mem_inter_iff, mem_preimage, mem_cylinder_iff, shift]
  refine ⟨fun ⟨h1, h2⟩ i hi ↦ ?_, fun h ↦ ⟨fun i hi ↦ h i (by lia), fun i hi ↦ h _ (by lia)⟩⟩
  rcases lt_or_ge i n with h | h
  · exact h1 i h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    exact h2 j (by lia)

theorem tail_cylinder {p : ProbabilityMeasure (ℕ → A)} {n : ℕ} {α : ℕ → A}
    (h : (p : Measure (ℕ → A)) (cylinder α n) ≠ 0) (m : ℕ) :
    (tail p n α : Measure (ℕ → A)) (cylinder (shift n α) m) =
      ((p : Measure (ℕ → A)) (cylinder α n))⁻¹ * (p : Measure (ℕ → A)) (cylinder α (n + m)) := by
  rw [tail_apply h (measurableSet_cylinder _ _), cylinder_inter_shift]

/-- The state after `m` more digits. -/
theorem tail_tail {p : ProbabilityMeasure (ℕ → A)} {n m : ℕ} {α : ℕ → A}
    (h : (p : Measure (ℕ → A)) (cylinder α (n + m)) ≠ 0) :
    tail (tail p n α) m (shift n α) = tail p (n + m) α := by
  have hn : (p : Measure (ℕ → A)) (cylinder α n) ≠ 0 := fun h0 ↦
    h (measure_mono_null (cylinder_anti α (Nat.le_add_right n m)) h0)
  have ht := measure_ne_top (p : Measure (ℕ → A)) (cylinder α n)
  have hi := ENNReal.inv_ne_zero.2 ht
  have hi' := ENNReal.inv_ne_top.2 hn
  have hm : (tail p n α : Measure (ℕ → A)) (cylinder (shift n α) m) ≠ 0 := by
    rw [tail_cylinder hn]
    exact mul_ne_zero hi h
  refine Subtype.ext (Measure.ext fun E hE ↦ ?_)
  change (tail (tail p n α) m (shift n α) : Measure (ℕ → A)) E = (tail p (n + m) α : Measure (ℕ → A)) E
  rw [tail_apply hm hE, tail_apply h hE, tail_cylinder hn,
    tail_apply hn ((measurableSet_cylinder _ _).inter (measurable_shift m hE)), preimage_inter,
    ← inter_assoc, cylinder_inter_shift, ENNReal.mul_inv (.inl hi) (.inl hi'), inv_inv]
  have : shift n ⁻¹' (shift m ⁻¹' E) = shift (A := A) (n + m) ⁻¹' E := by
    ext β
    have : shift m (shift n β) = shift (n + m) β := funext fun k ↦ by simp only [shift, add_assoc]
    rw [mem_preimage, mem_preimage, mem_preimage, this]
  rw [this, mul_mul_mul_comm, ENNReal.mul_inv_cancel hn ht, one_mul]

omit [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
/-- Almost every address has only cylinders of positive mass. -/
theorem ae_cylinder_ne_zero (p : ProbabilityMeasure (ℕ → A)) :
    ∀ᵐ α ∂(p : Measure (ℕ → A)), ∀ n, (p : Measure (ℕ → A)) (cylinder α n) ≠ 0 := by
  refine ae_all_iff.2 fun n ↦ ?_
  let r (α : ℕ → A) : Fin n → A := fun i ↦ α i
  have hc (α : ℕ → A) : cylinder α n = r ⁻¹' {r α} := by
    ext β
    simp only [mem_cylinder_iff, mem_preimage, mem_singleton_iff, funext_iff, r]
    exact ⟨fun h i ↦ h i i.2, fun h i hi ↦ h ⟨i, hi⟩⟩
  rw [ae_iff]
  simp only [not_not, hc]
  have hsub : {α : ℕ → A | (p : Measure (ℕ → A)) (r ⁻¹' {r α}) = 0} ⊆
      ⋃ v ∈ {v : Fin n → A | (p : Measure (ℕ → A)) (r ⁻¹' {v}) = 0}, r ⁻¹' {v} :=
    fun α hα ↦ mem_iUnion₂.2 ⟨r α, hα, rfl⟩
  exact measure_mono_null hsub ((measure_biUnion_null_iff (to_countable _)).2 fun v hv ↦ hv)

/-- The state depends measurably on the address, through finitely many digits. -/
theorem continuous_tail (p : ProbabilityMeasure (ℕ → A)) (n : ℕ) : Continuous (tail p n) :=
  continuous_iff_continuousAt.2 fun α ↦ (continuousAt_const (y := tail p n α)).congr <| by
    filter_upwards [(isClopen_cylinder α n).isOpen.mem_nhds (self_mem_cylinder α n)] with β hβ
    exact (tail_congr p hβ).symm

/-- The kernel which gives a state its own law. -/
@[expose] noncomputable def stateKernel (A : Type*) [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] :
    ProbabilityTheory.Kernel (ProbabilityMeasure (ℕ → A)) (ℕ → A) :=
  ⟨fun p ↦ p, measurable_subtype_coe⟩

instance : ProbabilityTheory.IsMarkovKernel (stateKernel A) := ⟨fun p ↦ p.2⟩

/-- **The Markov property.** Given the first `n` digits, the remaining address has the law of the
state. -/
theorem map_tail_shift (p : ProbabilityMeasure (ℕ → A)) (n : ℕ) :
    (p : Measure (ℕ → A)).map (fun α ↦ (tail p n α, shift n α)) =
      ((p : Measure (ℕ → A)).map (tail p n)).compProd (stateKernel A) := by
  have hm : Measurable (tail p n) := (continuous_tail p n).measurable
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply (hm.prodMk (measurable_shift n)) hE, Measure.compProd_apply hE,
    lintegral_map (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hE) hm]
  let r (α : ℕ → A) : Fin n → A := fun i ↦ α i
  have hr : Measurable r := Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
  have hU : (univ : Set (ℕ → A)) = ⋃ v, r ⁻¹' {v} := by ext; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun v ↦ r ⁻¹' {v}) := fun v w hvw ↦
    disjoint_singleton.2 hvw |>.preimage r
  have hS (v : Fin n → A) : MeasurableSet (r ⁻¹' {v}) := hr (measurableSet_singleton v)
  rw [← setLIntegral_univ, hU, lintegral_iUnion hS hdisj, ← univ_inter (_ ⁻¹' E), hU, iUnion_inter,
    measure_iUnion (fun v w hvw ↦ (hdisj hvw).mono inter_subset_left inter_subset_left)
      fun v ↦ (hS v).inter ((hm.prodMk (measurable_shift n)) hE)]
  refine tsum_congr fun v ↦ ?_
  rcases (r ⁻¹' {v}).eq_empty_or_nonempty with he | ⟨α, hα⟩
  · simp [he]
  have hc : r ⁻¹' {v} = cylinder α n := by
    ext β
    rw [← show r α = v from hα]
    simp only [mem_cylinder_iff, mem_preimage, mem_singleton_iff, funext_iff, r]
    exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h i i.2⟩
  rw [hc, setLIntegral_congr_fun (g := fun _ ↦ (tail p n α : Measure (ℕ → A)) (Prod.mk (tail p n α) ⁻¹' E))
    (measurableSet_cylinder α n) fun β hβ ↦ by rw [tail_congr p hβ]; rfl, setLIntegral_const]
  have hset : cylinder α n ∩ (fun α ↦ (tail p n α, shift n α)) ⁻¹' E =
      cylinder α n ∩ shift n ⁻¹' (Prod.mk (tail p n α) ⁻¹' E) := by
    ext β
    simp only [mem_inter_iff, mem_preimage]
    exact and_congr_right fun hβ ↦ by rw [tail_congr p hβ]
  rw [hset]
  rcases eq_or_ne ((p : Measure (ℕ → A)) (cylinder α n)) 0 with h0 | h0
  · rw [h0, mul_zero]
    exact measure_mono_null inter_subset_left h0
  · rw [tail_apply h0 (measurable_prodMk_left hE), mul_right_comm,
      ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]

end ScalarMultifractal.One.Pair
