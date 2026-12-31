module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.SimpleFuncDense

/-! Joint evaluation of continuous paths, and the joint law of the past and an independent path. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace MatrixChaos.Spectra

/-- A measurable function of a path and a point which is evaluation at every continuous path.
The path space carries the product measurable space. -/
theorem exists_measurable_path_eval {V E : Type*} [PseudoEMetricSpace V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V] [Nonempty V]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E] [Nonempty E] :
    ∃ e : (V → E) × V → E, Measurable e ∧ ∀ z, Continuous z → ∀ y, e (z, y) = z y := by
  let y₀ : V := Classical.arbitrary V
  let s (k : ℕ) : SimpleFunc V V :=
    SimpleFunc.approxOn id measurable_id Set.univ y₀ (Set.mem_univ _) k
  let f (k : ℕ) (p : (V → E) × V) : E := p.1 (s k p.2)
  have hf (k : ℕ) : Measurable (f k) :=
    ((s k).comp (Prod.snd : (V → E) × V → V) measurable_snd).measurable_bind
      (fun b (p : (V → E) × V) => p.1 b) fun b => (measurable_pi_apply b).comp measurable_fst
  refine ⟨fun p => limUnder atTop (fun k => f k p),
    (StronglyMeasurable.limUnder fun k => (hf k).stronglyMeasurable).measurable, fun z hz y => ?_⟩
  have hs : Tendsto (fun k => s k y) atTop (𝓝 y) :=
    SimpleFunc.tendsto_approxOn measurable_id (Set.mem_univ _) (by simp)
  exact ((hz.tendsto y).comp hs).limUnder_eq

/-- The joint law of a past variable and an independent path is that of the past variable and
an independent copy of the path. -/
theorem map_past_path_eq {Ω A Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → A} {W W' : Ω → Z}
    (hY : Measurable Y) (hW : Measurable W) (hW' : Measurable W')
    (hlaw : IdentDistrib W W' P P) (hind : IndepFun Y W P) :
    P.map (fun ω => (Y ω, W ω)) = (P.prod P).map (fun q => (Y q.1, W' q.2)) := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hW.aemeasurable).1 hind,
    hlaw.map_eq, Measure.map_prod_map P P hY hW']
  rfl

end MatrixChaos.Spectra
