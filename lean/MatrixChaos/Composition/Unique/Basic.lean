module

public import MatrixChaos.Frozen.Defs.IsCompFlow
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Uniqueness of the composition flow

Two flows of (e.comp.flow) for the same noise and intensity are indistinguishable
(`sections/01-statements.tex:221, 226, 235`). At each `(s, t, x)` both are the `L²` limit of the
same Euler compositions; they therefore agree a.s. on a countable dense subset of `{s ≤ t} × ℝ^d`,
and everywhere by continuity.
-/

public section

open MeasureTheory Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {g : ℝ≥0 → ℝ}
  {φ φ' : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Two flows of (e.comp.flow) for the same noise and intensity are indistinguishable. -/
theorem IsCompFlow.ae_eq (hφ : IsCompFlow P W g φ) (hφ' : IsCompFlow P W g φ') :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t → φ s t ω = φ' s t ω := by
  have hpt (s t : ℝ≥0) (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
      (fun ω => φ s t ω x) =ᵐ[P] fun ω => φ' s t ω x :=
    tendstoInMeasure_ae_unique
      (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (hφ.tendsto_euler s t hst x).2)
      (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (hφ'.tendsto_euler s t hst x).2)
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense
    {p : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) | p.1 ≤ p.2.1}
  have hD := (ae_ball_iff hDc).2 fun p _ => hpt p.1.1 p.1.2.1 p.2 p.1.2.2
  filter_upwards [hD] with ω hω s t hst
  funext x
  exact congrFun (Continuous.ext_on hDd (hφ.continuous ω).domRestrict
    (hφ'.continuous ω).domRestrict hω) ⟨(s, t, x), hst⟩

end MatrixChaos
