module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compInvFlow
import MatrixChaos.Composition.Cocycle.Flow
import MatrixChaos.Composition.Smooth.Version.Inverse
import MatrixChaos.Composition.Smooth.Version.Main
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! Proof of `MatrixChaos.ae_contDiff_compFlow`: the flow and its inverse are `C^∞`.

Almost surely the flow `φ_{0,t}` started at time `0` is `C^K` for every `K`
(`ae_contDiff_zero_compFlow`); the flow property `φ_{0,t} = φ_{s,t} ∘ φ_{0,s}` and the inverse function theorem
give the same for `φ_{s,t}` and its inverse (`contDiff_of_zero_start`)
(`sections/01-statements.tex:235-240`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Proposition 3.3(i), second assertion, second part: the flow is of class `C^∞`: almost surely
`φ_{s,t}` and `φ_{s,t}⁻¹` are `C^∞` for all `s ≤ t` (with `exists_isCompFlow`: the solution has a
version which is a flow of `C^∞` diffeomorphisms). -/
theorem ae_contDiff_compFlow (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q)
    {g : ℝ≥0 → ℝ} (hg : Continuous g) (hφ : IsCompFlow P W g φ) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t →
      ContDiff ℝ (⊤ : ℕ∞) (φ s t ω) ∧ ContDiff ℝ (⊤ : ℕ∞) (compInvFlow φ s t ω) := by
  have hK : ∀ᵐ ω ∂P, ∀ K : ℕ, ∀ t : ℝ≥0, ContDiff ℝ ((K + 1 : ℕ) : WithTop ℕ∞) (φ 0 t ω) := by
    rw [ae_all_iff]
    exact fun K => MatrixChaos.ae_contDiff_zero_compFlow hd hQ hW hg hφ K
  filter_upwards [hK, hφ.ae_comp hd hQ hW hg] with ω hKω hcomp s t hst
  have key (K : ℕ) : ContDiff ℝ ((K + 1 : ℕ) : WithTop ℕ∞) (φ s t ω) ∧
      ContDiff ℝ ((K + 1 : ℕ) : WithTop ℕ∞) (Function.invFun (φ s t ω)) :=
    contDiff_of_zero_start (φ := fun s t => φ s t ω) (n := ((K + 1 : ℕ) : WithTop ℕ∞))
      (by exact_mod_cast Nat.le_add_left 1 K) (fun s t hst => hcomp 0 s t zero_le hst)
      (fun s t hst => hφ.diffeo s t hst ω) (fun t => hKω K t) hst
  exact ⟨contDiff_infty.2 fun n => (key n).1.of_le (by exact_mod_cast Nat.le_succ n),
    contDiff_infty.2 fun n => (key n).2.of_le (by exact_mod_cast Nat.le_succ n)⟩

end MatrixChaos.Provider
