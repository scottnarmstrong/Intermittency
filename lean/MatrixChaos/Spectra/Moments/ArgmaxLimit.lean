module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Inverse moments of the largest of finitely many random fields, from the values of the field
which is the largest at a nearby point (`12-spectra.tex:109`). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MatrixChaos.Spectra

variable {Ω V J : Type*} [MeasurableSpace Ω] [TopologicalSpace V] [MeasurableSpace V] [Fintype J]
  [Nonempty J]

omit [MeasurableSpace V] in
/-- The field which is the largest at a nearby point tends to the largest field. -/
private theorem tendsto_argmax {h : J → V → ℝ} (hc : ∀ m, Continuous (h m)) {y : ℕ → V} {x : V}
    (hy : Tendsto y atTop (𝓝 x)) {S : ℕ → J} (hS : ∀ N m, h m (y N) ≤ h (S N) (y N)) :
    Tendsto (fun N => h (S N) x) atTop (𝓝 (⨆ m, h m x)) := by
  let D (N : ℕ) := ∑ m, |h m (y N) - h m x|
  have hD : Tendsto D atTop (𝓝 0) := by
    have h1 : Tendsto D atTop (𝓝 (∑ m, |h m x - h m x|)) := tendsto_finsetSum _ fun m _ =>
      ((((hc m).tendsto x).comp hy).sub_const _).abs
    simpa using h1
  have hDm (N : ℕ) (m : J) : |h m (y N) - h m x| ≤ D N :=
    Finset.single_le_sum (f := fun m => |h m (y N) - h m x|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ m)
  have hlow (N : ℕ) : (⨆ m, h m x) - 2 * D N ≤ h (S N) x := by
    rw [sub_le_iff_le_add]
    refine ciSup_le fun m => ?_
    have h1 := (abs_le.1 (hDm N m)).1
    have h2 := (abs_le.1 (hDm N (S N))).2
    linarith [hS N m]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hlow
    fun N => le_ciSup (f := fun m => h m x) (Set.finite_range _).bddAbove (S N)
  simpa using (tendsto_const_nhds (x := ⨆ m, h m x)).sub (hD.const_mul 2)

private theorem tendsto_lintegral_argmax_rpow_neg_aux {P : Measure Ω} [SFinite P] {μ : Measure V}
    [IsFiniteMeasure μ] {h : J → Ω → V → ℝ} (hm : ∀ m, Measurable fun z : V × Ω => h m z.2 z.1)
    (hc : ∀ m ω, Continuous (h m ω)) {r : ℝ} {K : ℝ≥0∞}
    (hK : K ≠ ⊤) (hbd : ∀ m x, ∫⁻ ω, ENNReal.ofReal (h m ω x) ^ (-r) ∂P ≤ K) {y : ℕ → V → V}
    (hy : ∀ x, Tendsto (fun N => y N x) atTop (𝓝 x)) {S : ℕ → V → Ω → J}
    (hSm : ∀ N, Measurable fun z : V × Ω => h (S N z.1 z.2) z.2 z.1)
    (hS : ∀ N x ω m, h m ω (y N x) ≤ h (S N x ω) ω (y N x)) :
    Tendsto (fun N => ∫⁻ x, ∫⁻ ω, ENNReal.ofReal (h (S N x ω) ω x) ^ (-r) ∂P ∂μ) atTop
      (𝓝 (∫⁻ x, ∫⁻ ω, ENNReal.ofReal (⨆ m, h m ω x) ^ (-r) ∂P ∂μ)) := by
  have hf (N : ℕ) : Measurable fun z : V × Ω => ENNReal.ofReal (h (S N z.1 z.2) z.2 z.1) ^ (-r) :=
    (hSm N).ennreal_ofReal.pow_const _
  have hb (m : J) : Measurable fun z : V × Ω => ENNReal.ofReal (h m z.2 z.1) ^ (-r) :=
    (hm m).ennreal_ofReal.pow_const _
  have hM : Measurable fun z : V × Ω => ENNReal.ofReal (⨆ m, h m z.2 z.1) ^ (-r) :=
    (Measurable.iSup hm).ennreal_ofReal.pow_const _
  simp only [← lintegral_prod _ (hf _).aemeasurable, ← lintegral_prod _ hM.aemeasurable]
  refine tendsto_lintegral_of_dominated_convergence
    (fun z => ∑ m, ENNReal.ofReal (h m z.2 z.1) ^ (-r)) hf (fun N => .of_forall fun z =>
      Finset.single_le_sum (f := fun m => ENNReal.ofReal (h m z.2 z.1) ^ (-r))
        (fun _ _ => zero_le) (Finset.mem_univ (S N z.1 z.2))) ?_ (.of_forall fun z => ?_)
  · rw [lintegral_finsetSum _ fun m _ => hb m]
    refine (ENNReal.sum_lt_top.2 fun m _ => ?_).ne
    rw [lintegral_prod _ (hb m).aemeasurable]
    refine (lintegral_mono fun x => hbd m x).trans_lt ?_
    rw [lintegral_const]
    finiteness
  · exact (ENNReal.continuous_rpow_const.tendsto _).comp (ENNReal.tendsto_ofReal
      (tendsto_argmax (fun m => hc m z.2) (hy z.1) fun N m => hS N z.1 z.2 m))

/-- The inverse moments of the field which is the largest at a nearby point, for simple functions
which tend to the identity, tend to those of the largest field. -/
theorem tendsto_lintegral_argmax_rpow_neg [MeasurableSpace J] [MeasurableSingletonClass J]
    [MeasurableSingletonClass V] {P : Measure Ω} [SFinite P] {μ : Measure V} [IsFiniteMeasure μ]
    {h : J → Ω → V → ℝ} (hm : ∀ m, Measurable fun z : V × Ω => h m z.2 z.1)
    (hc : ∀ m ω, Continuous (h m ω)) {r : ℝ} {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (hbd : ∀ m x, ∫⁻ ω, ENNReal.ofReal (h m ω x) ^ (-r) ∂P ≤ K) {g : ℕ → SimpleFunc V V}
    (hg : ∀ x, Tendsto (fun N => g N x) atTop (𝓝 x)) {A : V → Ω → J} (hA : ∀ x, Measurable (A x))
    (hmax : ∀ x ω m, h m ω x ≤ h (A x ω) ω x) :
    Tendsto (fun N => ∫⁻ x, ∫⁻ ω, ENNReal.ofReal (h (A (g N x) ω) ω x) ^ (-r) ∂P ∂μ) atTop
      (𝓝 (∫⁻ x, ∫⁻ ω, ENNReal.ofReal (⨆ m, h m ω x) ^ (-r) ∂P ∂μ)) := by
  refine tendsto_lintegral_argmax_rpow_neg_aux (S := fun N x ω => A (g N x) ω) hm hc hK hbd hg
    (fun N => ?_) fun N x ω m => hmax _ ω m
  have hsel : Measurable fun z : V × Ω => A (g N z.1) z.2 := by
    have h1 : Measurable fun z : (g N).range × Ω => A z.1.1 z.2 :=
      measurable_from_prod_countable_right fun i => hA i.1
    exact h1.comp ((((g N).measurable.subtype_mk (h := fun x => SimpleFunc.mem_range_self _ x)).comp
      measurable_fst).prodMk measurable_snd)
  exact (measurable_from_prod_countable_right (f := fun z : J × (V × Ω) => h z.1 z.2.2 z.2.1)
    hm).comp (hsel.prodMk measurable_id)

end MatrixChaos.Spectra
