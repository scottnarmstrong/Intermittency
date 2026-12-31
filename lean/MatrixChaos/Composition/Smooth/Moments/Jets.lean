module

public import MatrixChaos.Composition.Smooth.Moments.Driver
public import MatrixChaos.Composition.Smooth.Moments.Faa
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import MatrixChaos.Composition.Driver.Measurable
import MatrixChaos.Composition.Moments.Jacobian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The arrays of jets of the increments of a `IsFlowDriverK`

The array `jetArr i Δ y` of the jets of orders `≤ i` of an increment `Δ = V_{u'} - V_u` at a point is
a field of the point which is continuous, measurable for the `σ`-algebra of the increments,
integrable and centred, with diffusive moments (`i ≤ k + 1`).
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0} {k : ℕ}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Continuity of the evaluation of the `m`-th jet on a basis tuple. -/
theorem flowJet_continuous_apply {m : ℕ} (a : Fin m → Fin d) :
    Continuous fun L : ContinuousMultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) => L (basisTuple a) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d)) (basisTuple a)).continuous

/-- The jets of the increment are continuous in the point. -/
theorem IsFlowDriverK.continuous_jetArr (h : IsFlowDriverK k P 𝓕 s₀ Λ V) {i : ℕ} (hi : i ≤ k + 2)
    (u u' : ℝ≥0) (ω : Ω) :
    Continuous fun y => jetArr i (fun z => V u' ω z - V u ω z) y :=
  continuous_pi fun m => continuous_pi fun a =>
    (flowJet_continuous_apply a).comp
      ((h.contDiff_increment u u' ω).continuous_iteratedFDeriv
        (by exact_mod_cast (Nat.le_of_lt_succ m.2).trans hi))

/-- The jets of a random smooth field are measurable at a point, for any `σ`-algebra which sees
the field at every point. -/
theorem measurable_jetArr_of {f : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {N : WithTop ℕ∞} {i : ℕ} (hf : ∀ ω, ContDiff ℝ N (f ω)) (hi : (i : WithTop ℕ∞) ≤ N)
    {m : MeasurableSpace Ω} (hm : ∀ y, StronglyMeasurable[m] fun ω => f ω y)
    (y : EuclideanSpace ℝ (Fin d)) : Measurable[m] fun ω => jetArr i (f ω) y := by
  refine @Measurable.of_eval _ _ _ m _ _ fun j => @Measurable.of_eval _ _ _ m _ _ fun a => ?_
  exact ((flowJet_continuous_apply a).comp_stronglyMeasurable
    (measurable_jet_comp (m := m) hf hm
      ((by exact_mod_cast (Nat.le_of_lt_succ j.2) : ((j : ℕ) : WithTop ℕ∞) ≤ i).trans hi)
      measurable_const)).measurable

/-- The jets of the increment are measurable for any `σ`-algebra which sees the increments. -/
theorem IsFlowDriverK.measurable_jetArr (h : IsFlowDriverK k P 𝓕 s₀ Λ V) {i : ℕ} (hi : i ≤ k + 2)
    (u u' : ℝ≥0) {m : MeasurableSpace Ω}
    (hm : ∀ y, StronglyMeasurable[m] fun ω => V u' ω y - V u ω y) (y : EuclideanSpace ℝ (Fin d)) :
    Measurable[m] fun ω => jetArr i (fun z => V u' ω z - V u ω z) y :=
  measurable_jetArr_of (fun ω => h.contDiff_increment u u' ω) (by exact_mod_cast hi) hm y

/-- The jets of orders `≤ k + 1` of the increment are integrable and centred. -/
theorem IsFlowDriverK.integral_jetArr [IsFiniteMeasure P] (h : IsFlowDriverK k P 𝓕 s₀ Λ V)
    {i : ℕ} (hi : i ≤ k + 1) {u u' : ℝ≥0} (hu : s₀ ≤ u) (huu' : u ≤ u') (hu' : u' ≤ Λ)
    (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω => jetArr i (fun z => V u' ω z - V u ω z) y) P ∧
      ∫ ω, jetArr i (fun z => V u' ω z - V u ω z) y ∂P = 0 := by
  obtain ⟨c, hc⟩ := h.moment_k 1
  have hfm : ∀ y, StronglyMeasurable fun ω => V u' ω y - V u ω y := fun y =>
    ((h.measurable u' y).sub (h.measurable u y)).stronglyMeasurable
  have hint : ∀ m : Fin (i + 1), Integrable (fun ω =>
      iteratedFDeriv ℝ m (fun z => V u' ω z - V u ω z) y) P := fun m => by
    have hm : (m : ℕ) ≤ k + 2 := (Nat.le_of_lt_succ m.2).trans (by omega)
    refine (integrable_norm_iff (measurable_jet_comp (fun ω => h.contDiff_increment u u' ω) hfm
      (by exact_mod_cast hm) measurable_const).aestronglyMeasurable).1 ?_
    simpa only [pow_one] using (hc m hm u u' y hu huu' hu').1
  have hco : ∀ (m : Fin (i + 1)) (a : Fin m → Fin d), Integrable (fun ω =>
      iteratedFDeriv ℝ m (fun z => V u' ω z - V u ω z) y (basisTuple a)) P := fun m a =>
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (basisTuple a)).integrable_comp (hint m)
  have hi' : Integrable (fun ω => jetArr i (fun z => V u' ω z - V u ω z) y) P :=
    integrable_pi_iff.2 fun m => integrable_pi_iff.2 fun a => hco m a
  refine ⟨hi', ?_⟩
  funext m
  rw [eval_integral fun m => (integrable_pi_iff.1 hi' m)]
  funext a
  refine (eval_integral (fun a => hco m a) a).trans ?_
  change ∫ ω, iteratedFDeriv ℝ m (fun z => V u' ω z - V u ω z) y (basisTuple a) ∂P = 0
  have e := ContinuousLinearMap.integral_comp_comm (ContinuousMultilinearMap.apply ℝ
    (fun _ : Fin m => EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) (basisTuple a))
    (hint m)
  rw [h.jet_centred m (by exact_mod_cast (Nat.le_of_lt_succ m.2).trans hi) u u' y hu huu' hu'] at e
  simpa using e

/-- The value on a basis tuple is at most the norm of the multilinear map. -/
theorem flowJet_norm_apply_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {m : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin d)) G)
    (a : Fin m → Fin d) : ‖L (basisTuple a)‖ ≤ ‖L‖ := by
  refine (L.le_opNorm _).trans (le_of_eq ?_)
  simp [basisTuple]

/-- The array of a multilinear map is at most the sum of the norms. -/
theorem flowJet_norm_arr_le {m : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))) : ‖fun a : Fin m → Fin d => L (basisTuple a)‖ ≤ ‖L‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => flowJet_norm_apply_le L a

/-- The `L^m` norm in `∫⁻` form. -/
theorem flowJet_lintegral_enorm_pow_le {G : Type*} [NormedAddCommGroup G] {m : ℕ} {X : Ω → G}
    {c : ℝ} (hi : Integrable (fun ω => ‖X ω‖ ^ m) P) (hc : ∫ ω, ‖X ω‖ ^ m ∂P ≤ c) :
    ∫⁻ ω, ‖X ω‖ₑ ^ m ∂P ≤ ENNReal.ofReal c := by
  have e : ∀ ω, ‖X ω‖ₑ ^ m = ENNReal.ofReal (‖X ω‖ ^ m) := fun ω => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun ω => by positivity)]
  exact ENNReal.ofReal_le_ofReal hc

/-- Conditional-moment input: the `m`-th moments of the array of jets of an increment at a point,
for `m = 2` and `m = q`. -/
theorem IsFlowDriverK.exists_lintegral_jetArr_le [IsProbabilityMeasure P]
    (h : IsFlowDriverK k P 𝓕 s₀ Λ V) {i : ℕ} (hi : i ≤ k + 1) (q : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ m : ℕ, m = 2 ∨ m = q → ∀ u u' : ℝ≥0, s₀ ≤ u → u ≤ u' → u' ≤ Λ →
      ∀ y : EuclideanSpace ℝ (Fin d),
      ∫⁻ ω, ‖jetArr i (fun z => V u' ω z - V u ω z) y‖ₑ ^ m ∂P ≤
        ENNReal.ofReal (c * ((u' - u : ℝ≥0) : ℝ) ^ ((m : ℝ) / 2)) := by
  have one : ∀ m : ℕ, ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ c, c₀ ≤ c → ∀ u u' : ℝ≥0, s₀ ≤ u → u ≤ u' → u' ≤ Λ →
      ∀ y : EuclideanSpace ℝ (Fin d),
      ∫⁻ ω, ‖jetArr i (fun z => V u' ω z - V u ω z) y‖ₑ ^ m ∂P ≤
        ENNReal.ofReal (c * ((u' - u : ℝ≥0) : ℝ) ^ ((m : ℝ) / 2)) := by
    intro m
    by_cases hm : m = 0
    · subst hm
      refine ⟨1, zero_le_one, fun c hc u u' _ _ _ y => ?_⟩
      simp only [pow_zero, lintegral_const, measure_univ, Nat.cast_zero, zero_div,
        Real.rpow_zero, mul_one]
      exact ENNReal.ofReal_one.symm.le.trans (ENNReal.ofReal_le_ofReal (hc.trans' le_rfl))
    obtain ⟨C, hC⟩ := h.moment_k m
    refine ⟨max C 0 * ((Fintype.card (Fin (i + 1)) : ℝ) ^ m * Fintype.card (Fin (i + 1))),
      by positivity, fun c hc u u' hu huu' hu' y => ?_⟩
    have hfm : ∀ y, StronglyMeasurable fun ω => V u' ω y - V u ω y := fun y =>
      ((h.measurable u' y).sub (h.measurable u y)).stronglyMeasurable
    have hjm : ∀ j : Fin (i + 1), StronglyMeasurable fun ω =>
        iteratedFDeriv ℝ j (fun z => V u' ω z - V u ω z) y := fun j =>
      measurable_jet_comp (fun ω => h.contDiff_increment u u' ω) hfm
        (by exact_mod_cast (Nat.le_of_lt_succ j.2).trans (by omega)) measurable_const
    have hmem : ∀ j : Fin (i + 1), MemLp (fun ω =>
        iteratedFDeriv ℝ j (fun z => V u' ω z - V u ω z) y) m P := fun j => by
      have hj : (j : ℕ) ≤ k + 2 := (Nat.le_of_lt_succ j.2).trans (by omega)
      refine (integrable_norm_rpow_iff (hjm j).aestronglyMeasurable
        (Nat.cast_ne_zero.2 hm) (ENNReal.natCast_ne_top m)).1 ?_
      simpa only [ENNReal.toReal_natCast, Real.rpow_natCast] using (hC j hj u u' y hu huu' hu').1
    have hβ : ∀ j : Fin (i + 1), ∫ ω, ‖iteratedFDeriv ℝ j (fun z => V u' ω z - V u ω z) y‖ ^ m ∂P ≤
        C * ((u' - u : ℝ≥0) : ℝ) ^ ((m : ℝ) / 2) := fun j =>
      (hC j ((Nat.le_of_lt_succ j.2).trans (by omega)) u u' y hu huu' hu').2
    have hle : ∀ ω, ‖jetArr i (fun z => V u' ω z - V u ω z) y‖ ≤
        ∑ j : Fin (i + 1), ‖iteratedFDeriv ℝ j (fun z => V u' ω z - V u ω z) y‖ := fun ω =>
      (pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)).2 fun j =>
        (flowJet_norm_arr_le _).trans (single_le_sum (f := fun j : Fin (i + 1) =>
          ‖iteratedFDeriv ℝ j (fun z => V u' ω z - V u ω z) y‖) (fun _ _ => norm_nonneg _)
          (mem_univ j))
    have key : Integrable (fun ω => ‖jetArr i (fun z => V u' ω z - V u ω z) y‖ ^ m) P ∧
        ∫ ω, ‖jetArr i (fun z => V u' ω z - V u ω z) y‖ ^ m ∂P ≤
          (Fintype.card (Fin (i + 1)) : ℝ) ^ m *
            (Fintype.card (Fin (i + 1)) * (C * ((u' - u : ℝ≥0) : ℝ) ^ ((m : ℝ) / 2))) :=
      flowMoment_norm_pow_le_sum (P := P) (q := m) (ι := Fin (i + 1)) (E := ℝ) hm
        (Y := fun (j : Fin (i + 1)) ω => ‖iteratedFDeriv ℝ j (fun z => V u' ω z - V u ω z) y‖)
        (h.measurable_jetArr (i := i) (by omega) u u' (fun y => hfm y) y).aestronglyMeasurable
        (fun ω => by simpa only [norm_norm] using hle ω) (fun j => (hmem j).norm)
        (fun j => by simpa only [norm_norm] using hβ j)
    refine flowJet_lintegral_enorm_pow_le key.1 (key.2.trans ?_)
    have hδ : 0 ≤ ((u' - u : ℝ≥0) : ℝ) ^ ((m : ℝ) / 2) := Real.rpow_nonneg (NNReal.coe_nonneg _) _
    calc ((Fintype.card (Fin (i + 1)) : ℝ) ^ m *
          (Fintype.card (Fin (i + 1)) * (C * ((u' - u : ℝ≥0) : ℝ) ^ ((m : ℝ) / 2))))
        ≤ ((Fintype.card (Fin (i + 1)) : ℝ) ^ m *
          (Fintype.card (Fin (i + 1)) * (max C 0 * ((u' - u : ℝ≥0) : ℝ) ^ ((m : ℝ) / 2)))) := by
          gcongr
          exact le_max_left _ _
      _ = (max C 0 * ((Fintype.card (Fin (i + 1)) : ℝ) ^ m * Fintype.card (Fin (i + 1)))) *
          ((u' - u : ℝ≥0) : ℝ) ^ ((m : ℝ) / 2) := by ring
      _ ≤ c * ((u' - u : ℝ≥0) : ℝ) ^ ((m : ℝ) / 2) := by gcongr
  obtain ⟨a, ha0, ha⟩ := one 2
  obtain ⟨e, he0, he⟩ := one q
  refine ⟨max a e, (ha0.trans (le_max_left _ _)), fun m hm u u' hu huu' hu' y => ?_⟩
  rcases hm with rfl | rfl
  · exact ha _ (le_max_left _ _) u u' hu huu' hu' y
  · exact he _ (le_max_right _ _) u u' hu huu' hu' y

end MatrixChaos
