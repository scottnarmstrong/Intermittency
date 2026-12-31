module

public import LagrangianIntermittency.Frozen.Defs.windowOf
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import LagrangianIntermittency.Frozen.windowOf_apply
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Measurability of the window of a process (`01-statements.tex:362–364`)

`windowOf a b τ (f x)` is a measurable (or a.e.-measurable) function of the parameter `x`, with
values in `C([a,b]; E)` with its Borel σ-algebra, as soon as each `f · t` is.
-/

public section

open MeasureTheory TopologicalSpace Filter
open scoped NNReal Topology

namespace LagrangianIntermittency.Laws

variable {S E : Type*} [MeasurableSpace S] [TopologicalSpace E] [SecondCountableTopology E]
  [PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E] [Zero E] {a b τ : ℝ}
  {f : S → ℝ≥0 → E}

/-- The window of a process is measurable in the parameter when the process is measurable at
every time and continuous on the window for every parameter. -/
theorem lljoint_measurable_windowOf (hf : ∀ t, Measurable fun x ↦ f x t)
    (hc : ∀ x, Continuous fun s : Set.Icc a b ↦ f x ((s : ℝ) * τ).toNNReal) :
    Measurable fun x ↦ windowOf a b τ (f x) := by
  refine ContinuousMap.measurable_iff_eval.2 fun s ↦ ?_
  simp only [windowOf_apply (hc _)]
  exact hf _

/-- The window of a process is a.e.-measurable in the parameter when the process is
a.e.-measurable at every time and continuous on the window for almost every parameter. -/
theorem lljoint_aemeasurable_windowOf {μ : Measure S} (hf : ∀ t, AEMeasurable (fun x ↦ f x t) μ)
    (hc : ∀ᵐ x ∂μ, Continuous fun s : Set.Icc a b ↦ f x ((s : ℝ) * τ).toNNReal) :
    AEMeasurable (fun x ↦ windowOf a b τ (f x)) μ := by
  classical
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense (Set.Icc a b)
  set t : Set.Icc a b → ℝ≥0 := fun s ↦ ((s : ℝ) * τ).toNNReal with ht
  set P : S → Prop := fun x ↦ Continuous (fun s : Set.Icc a b ↦ f x (t s)) ∧
    ∀ s ∈ D, f x (t s) = (hf (t s)).mk _ x with hP
  have hPae : ∀ᵐ x ∂μ, P x :=
    hc.and ((ae_ball_iff hDc).2 fun s _ ↦ (hf (t s)).ae_eq_mk)
  set T : Set S := toMeasurable μ {x | ¬ P x} with hT
  have hTP : ∀ x ∉ T, P x := fun x hx ↦
    not_not.1 fun h ↦ hx (subset_toMeasurable μ _ h)
  have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
  set G : S → C(Set.Icc a b, E) := fun x ↦ if x ∈ T then 0 else windowOf a b τ (f x) with hG
  have hGD : ∀ s ∈ D, Measurable fun x ↦ G x s := by
    intro s hs
    have : (fun x ↦ G x s) = fun x ↦ if x ∈ T then 0 else (hf (t s)).mk _ x := by
      funext x
      by_cases hx : x ∈ T
      · simp [hG, hx]
      · simp only [hG, hx, ite_false]
        rw [windowOf_apply (hTP x hx).1]
        exact (hTP x hx).2 s hs
    rw [this]
    exact Measurable.ite hTm measurable_const (hf (t s)).measurable_mk
  have hGm : Measurable G := by
    refine ContinuousMap.measurable_iff_eval.2 fun s ↦ ?_
    obtain ⟨u, huD, hu⟩ := mem_closure_iff_seq_limit.1 (hDd s)
    exact measurable_of_tendsto_metrizable (fun n ↦ hGD _ (huD n))
      (tendsto_pi_nhds.2 fun x ↦ ((G x).continuous.tendsto s).comp hu)
  refine ⟨G, hGm, ?_⟩
  have hT0 : ∀ᵐ x ∂μ, x ∉ T := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [hT, measure_toMeasurable]
    exact ae_iff.1 hPae
  filter_upwards [hT0] with x hx
  simp [hG, hx]

end LagrangianIntermittency.Laws
