module

public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.compInvFlow
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.testMatrix
import MatrixChaos.Composition.BackProv.Measurable
import MatrixChaos.Composition.Signed.Ibp.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Integral.Prod

/-! # The pairing `⟨Φ, E_t⟩` through the inverse flow

`sections/07-pf-composition.tex:8-11`: for every `ω`, integrating by parts,
`⟨Φ, E_t⟩ = ∫ g(x) · Y_t(x) dx` with `g = -div Φ`. Since `(ω, x) ↦ Y_t(ω, x)` is jointly measurable
(measurable in `ω`, continuous in `x`), each `⟨Φ, E_t⟩` is a random variable.
-/

public section

open MeasureTheory

open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- `(ω, x) ↦ Y_{0,t}(ω, x)` is jointly measurable. -/
theorem IsCompFlow.measurable_uncurry_compInvFlow (hφ : IsCompFlow P W g φ) (t : ℝ≥0) :
    Measurable (Function.uncurry fun ω x => compInvFlow φ 0 t ω x) := by
  have h := measurable_uncurry_of_continuous_of_measurable
    (u := fun x ω => compInvFlow φ 0 t ω x)
    (fun ω => (hφ.diffeo 0 t bot_le ω).2.2.continuous) (hφ.measurable_compInvFlow bot_le)
  exact h.comp measurable_swap

/-- Integration by parts against the inverse flow, for every `ω`:
`⟨Φ, E_t⟩ = -∫ (div Φ)(x) · Y_t(x) dx`. -/
theorem IsCompFlow.funPairing_compE_eq (hφ : IsCompFlow P W g φ) (t : ℝ≥0)
    (Φ : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (ω : Ω) :
    funPairing (testMatrix Φ) (compE φ 0 t ω) =
      -∫ x, ∑ j, (jacobian (fun z i => Φ i j z) x).trace * compInvFlow φ 0 t ω x j :=
  integral_frob_jacobian_transpose
    ((PiLp.contDiff_ofLp (𝕜 := ℝ) ..).comp (hφ.diffeo 0 t bot_le ω).2.2)
    (fun i j => ((Φ i j).contDiff).of_le (by simp)) fun i j => (Φ i j).hasCompactSupport

/-- The divergence of a column of a matrix test function is continuous with compact support. -/
theorem continuous_and_hasCompactSupport_trace_jacobian {d : ℕ}
    (v : Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    Continuous (fun x => (jacobian (fun z i => v i z) x).trace) ∧
      HasCompactSupport (fun x => (jacobian (fun z i => v i z) x).trace) := by
  have hc : ∀ i, ContDiff ℝ 1 (v i) := fun i => ((v i).contDiff).of_le (by simp)
  have : (fun x => (jacobian (fun z i => v i z) x).trace) =
      fun x => ∑ i, fderiv ℝ (v i) x (EuclideanSpace.single i 1) := by
    funext x
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.sum_congr rfl fun i _ => jacobian_apply_of_differentiableAt
      (Y := fun z i => v i z) (differentiableAt_pi.2 fun i => (hc i).differentiable one_ne_zero x) i i
  rw [this]
  refine ⟨continuous_finsetSum _ fun i _ =>
    ((hc i).continuous_fderiv one_ne_zero).clm_apply continuous_const, ?_⟩
  have h (s : Finset (Fin d)) : HasCompactSupport
      (fun x => ∑ i ∈ s, fderiv ℝ (v i) x (EuclideanSpace.single i 1)) := by
    induction s using Finset.induction_on with
    | empty => simpa using HasCompactSupport.intro isCompact_empty (by simp)
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact ((v i).hasCompactSupport.fderiv_apply ℝ _).add ih
  exact h _


end MatrixChaos
