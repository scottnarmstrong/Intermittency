module

public import ScalarMultifractal.Stationary.State.Chain
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The chain with its digits (Section 10b.1, Step 5)

Source: `sections/10b-heights.tex:38`. For a law `Q` of the states, `pathLaw Q` is the law of a state
`(p, g) ∼ Q` and of an address with the law `p`. One step of the chain sends the state to the state
after the first digit and removes this digit from the address. If `Q` is stationary, this map preserves
`pathLaw Q`. -/

public section

open MeasureTheory Set PiNat ProbabilityTheory
open ScalarMultifractal.One.Pair (shift measurable_shift isClopen_cylinder measurableSet_cylinder)
open scoped ENNReal

namespace ScalarMultifractal.Stationary

variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
  [BorelSpace A] {G : Type*}

section Address

variable [Nonempty A]

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
/-- The conditional laws of a conditional law. -/
theorem condLaw_condLaw (p : AddressLaw A) (α : ℕ → A) (j k : ℕ) :
    condLaw (condLaw p α j) (shift j α) k = condLaw p α (j + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change child (condLaw (condLaw p α j) (shift j α) k) (α (j + k)) = child (condLaw p α (j + k)) (α (j + k))
    rw [ih]

/-- On a cylinder the remaining address has the conditional law. -/
theorem map_shift_restrict_cylinder (p : AddressLaw A) (α : ℕ → A) (n : ℕ) :
    ((p : Measure (ℕ → A)).restrict (cylinder α n)).map (shift n) =
      (p : Measure (ℕ → A)) (cylinder α n) • (condLaw p α n : Measure (ℕ → A)) := by
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply (measurable_shift n) hE, Measure.restrict_apply (measurable_shift n hE),
    inter_comm, measure_cylinder_inter p α n hE]
  rfl

/-- The mean over a cylinder of a function of the remaining address. -/
theorem setIntegral_cylinder_shift (p : AddressLaw A) (α : ℕ → A) (n : ℕ) {f : (ℕ → A) → ℝ}
    (hf : Measurable f) : ∫ β in cylinder α n, f (shift n β) ∂(p : Measure (ℕ → A)) =
      (p : Measure (ℕ → A)).real (cylinder α n) * ∫ β, f β ∂(condLaw p α n : Measure (ℕ → A)) := by
  rw [← integral_map (measurable_shift n).aemeasurable hf.aestronglyMeasurable,
    map_shift_restrict_cylinder, integral_smul_measure, smul_eq_mul]
  rfl

end Address

variable [MeasurableSpace G]

/-- The kernel which gives a state `(p, g)` the law `p` of its address. -/
noncomputable def addressKernel (A G : Type*) [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace G] : Kernel (State A G) (ℕ → A) :=
  (One.Pair.stateKernel A).comap Prod.fst measurable_fst

theorem addressKernel_apply (x : State A G) : addressKernel A G x = (x.1 : Measure (ℕ → A)) := by
  rw [addressKernel, Kernel.comap_apply]
  rfl

instance : IsMarkovKernel (addressKernel A G) := ⟨fun x ↦ by
  rw [addressKernel_apply]
  infer_instance⟩

/-- The law of a `Q`-distributed state `(p, g)` and of an address with the law `p`. -/
@[expose] noncomputable def pathLaw (Q : Measure (State A G)) : Measure (State A G × (ℕ → A)) :=
  Q.compProd (addressKernel A G)

theorem ae_ae_of_ae_pathLaw {Q : Measure (State A G)} [SFinite Q] {s : State A G × (ℕ → A) → Prop}
    (h : ∀ᵐ y ∂pathLaw Q, s y) : ∀ᵐ x ∂Q, ∀ᵐ α ∂(x.1 : Measure (ℕ → A)), s (x, α) :=
  (Measure.ae_ae_of_ae_compProd h).mono fun x hx ↦ by rwa [addressKernel_apply] at hx

variable [Nonempty A]

/-- One step of the chain: the state after the first digit, and the remaining address. -/
@[expose] noncomputable def pathStep (θ : A → G → G) (y : State A G × (ℕ → A)) : State A G × (ℕ → A) :=
  (transition θ (y.2 0) y.1, shift 1 y.2)

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] [MeasurableSpace G] in
theorem iterate_pathStep (θ : A → G → G) (x : State A G) (α : ℕ → A) (n : ℕ) :
    (pathStep θ)^[n] (x, α) = (states θ x α n, shift n α) := by
  induction n with
  | zero => exact Prod.ext rfl (funext fun k ↦ congrArg α (zero_add k).symm)
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    exact Prod.ext rfl (funext fun k ↦ congrArg α (add_assoc n 1 k).symm)

variable [TopologicalSpace G] [BorelSpace G] {θ : A → G → G}

theorem measurable_pathStep (hθ : ∀ i, Continuous (θ i)) : Measurable (pathStep θ) := by
  have h : Measurable fun x : State A G × A ↦ transition θ x.2 x.1 :=
    measurable_from_prod_countable_left fun i ↦ measurable_transition hθ i
  exact (h.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))).prodMk
    ((measurable_shift 1).comp measurable_snd)

/-- **Stationarity of the chain with its digits.** -/
theorem measurePreserving_pathStep (hθ : ∀ i, Continuous (θ i)) {Q : Measure (State A G)} [SFinite Q]
    (hQ : (chainKernel θ hθ).Invariant Q) : MeasurePreserving (pathStep θ) (pathLaw Q) (pathLaw Q) := by
  refine ⟨measurable_pathStep hθ, Measure.ext fun E hE ↦ ?_⟩
  have hm : Measurable fun x : State A G ↦ addressKernel A G x (Prod.mk x ⁻¹' E) :=
    Kernel.measurable_kernel_prodMk_left hE
  rw [Measure.map_apply (measurable_pathStep hθ) hE, pathLaw,
    Measure.compProd_apply (measurable_pathStep hθ hE), Measure.compProd_apply hE]
  conv_rhs => rw [← hQ, Measure.lintegral_bind (Kernel.measurable _).aemeasurable hm.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hU : Prod.mk x ⁻¹' (pathStep θ ⁻¹' E) =
      ⋃ i, firstDigit i ∩ shift 1 ⁻¹' (Prod.mk (transition θ i x) ⁻¹' E) := by
    ext α
    simp [pathStep, firstDigit]
  have hdisj : Pairwise (Function.onFun Disjoint fun i ↦
      (firstDigit i : Set (ℕ → A)) ∩ shift 1 ⁻¹' (Prod.mk (transition θ i x) ⁻¹' E)) := fun i j hij ↦
    Set.disjoint_left.2 fun α hi hj ↦ hij ((show α 0 = i from hi.1).symm.trans hj.1)
  have hE' (i : A) : MeasurableSet (Prod.mk (transition θ i x) ⁻¹' E) := measurable_prodMk_left hE
  rw [addressKernel_apply, hU, measure_iUnion hdisj fun i ↦
    (measurableSet_firstDigit i).inter (measurable_shift 1 (hE' i)), tsum_fintype, chainKernel_apply,
    lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ hm, measure_firstDigit_inter _ _ (hE' i),
    addressKernel_apply]
  rfl

end ScalarMultifractal.Stationary
