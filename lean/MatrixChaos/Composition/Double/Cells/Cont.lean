module

public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.compInvFlow
public import MatrixChaos.Frozen.Defs.jacobian
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Regularity of `compE` in `(ω, x)` (`sections/07-pf-composition.tex:73`)

For a composition flow, `x ↦ E_u(x)` is continuous (the inverse flow is `C¹`).
-/

public section

open MeasureTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- `x ↦ E_u(x)` is continuous for every `ω`. -/
theorem continuous_compE {g : ℝ≥0 → ℝ} (hφ : IsCompFlow P W g φ) (u : ℝ≥0) (ω : Ω) :
    Continuous (compE φ 0 u ω) := by
  have h : ContDiff ℝ 1 fun y => (compInvFlow φ 0 u ω y : Fin d → ℝ) :=
    PiLp.contDiff_ofLp.comp (hφ.diffeo 0 u zero_le ω).2.2
  have hf := h.continuous_fderiv one_ne_zero
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [compE, jacobian, transpose_apply, of_apply]
  exact (continuous_apply j).comp ((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1)).continuous.comp hf)

end MatrixChaos
