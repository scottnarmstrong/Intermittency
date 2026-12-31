module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! # Joint measurability of continuous modifications

A jointly measurable family which at every parameter has a modification with continuous paths
has a jointly measurable version with continuous paths (the version of
`sections/08-pf-separable.tex:12`). A continuous path is determined by its values on a countable
dense set of times, and by the Lusin–Souslin theorem it is a measurable function of them. -/

public section

open MeasureTheory Set TopologicalSpace
open scoped NNReal

namespace MatrixChaos.Separable

/-- If for each `x` the jointly measurable family `F` agrees at each time almost surely with
the continuous path `Y x`, then the paths `Y x` have a version which is jointly measurable
in `(ω, x)`. -/
theorem exists_measurable_continuousMap_version {Ω S E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [Nonempty E] {P : Measure Ω}
    (F : ℝ≥0 → Ω × S → E) (hF : ∀ t, Measurable (F t)) (Y : S → Ω → C(ℝ≥0, E))
    (hY : ∀ x t, (fun ω => F t (ω, x)) =ᵐ[P] fun ω => Y x ω t) :
    ∃ V : Ω × S → C(ℝ≥0, E), Measurable V ∧ ∀ x, (fun ω => V (ω, x)) =ᵐ[P] Y x := by
  let q := denseSeq ℝ≥0
  let ρ : C(ℝ≥0, E) → ℕ → E := fun f n => f (q n)
  have hρc : Continuous ρ := continuous_pi fun n => continuous_eval_const (q n)
  have hρi : Function.Injective ρ := fun f g h => DFunLike.coe_injective <|
    (denseRange_denseSeq ℝ≥0).equalizer f.continuous g.continuous h
  have hρ := hρc.measurableEmbedding hρi
  let c : E := Classical.arbitrary E
  refine ⟨fun p => Function.extend ρ id (fun _ => .const _ c) (fun n => F (q n) p),
    (hρ.measurable_extend measurable_id measurable_const).comp
      (Measurable.of_eval fun n => hF (q n)), fun x => ?_⟩
  filter_upwards [ae_all_iff.2 fun n => hY x (q n)] with ω hω
  have h : (fun n => F (q n) (ω, x)) = ρ (Y x ω) := funext hω
  simp only [h, hρi.extend_apply, id_eq]

end MatrixChaos.Separable
