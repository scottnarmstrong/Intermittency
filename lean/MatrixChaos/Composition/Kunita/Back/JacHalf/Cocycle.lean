module

public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.compE
import MatrixChaos.Composition.Kunita.Back.JacHalf.Norm
import MatrixChaos.Composition.NvJacobian.Entry
import MatrixChaos.Frozen.ae_compE_cocycle

/-! # The row cocycle of `E`

Almost surely, for `r ≤ s ≤ t`, `E_{r,t}(x) = E_{s,t}(x) E_{r,s}(Y_{s,t}(x))` entrywise (the chain rule
for `Y_{r,t} = Y_{r,s} ∘ Y_{s,t}`; `ae_compE_cocycle` states this for `r = 0` only)
(`sections/01-statements.tex:235-240`).
-/

public section

open MeasureTheory
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- **The cocycle of `E`, entrywise, almost surely.** -/
theorem ae_compE_entry_comp (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q)
    (hg : Continuous g) (hφ : IsCompFlow P W g φ) :
    ∀ᵐ ω ∂P, ∀ r s t : ℝ≥0, r ≤ s → s ≤ t → ∀ (x : EuclideanSpace ℝ (Fin d)) (a b : Fin d),
      compE φ r t ω x a b = ∑ m, compE φ s t ω x a m * compE φ r s ω (compInvFlow φ s t ω x) m b := by
  filter_upwards [ae_compE_cocycle hd hQ hW hg hφ] with ω hω r s t hrs hst x a b
  have h1 : DifferentiableAt ℝ (compInvFlow φ s t ω) x :=
    ((hφ.diffeo s t hst ω).2.2.differentiable one_ne_zero) x
  have h2 : DifferentiableAt ℝ (compInvFlow φ r s ω) (compInvFlow φ s t ω x) :=
    ((hφ.diffeo r s hrs ω).2.2.differentiable one_ne_zero) _
  simp only [compE, nvJac_apply_fderiv]
  rw [(hω r s t hrs hst).1, Function.comp_def, fderiv_fun_comp x h2 h1,
    ContinuousLinearMap.comp_apply, jacHalf_clm_apply]

end MatrixChaos
