module

public import MatrixChaos.Composition.Forward.Cocycle
public import MatrixChaos.Frozen.Defs.IsCompFlow
import Mathlib.Topology.Separation.Hausdorff

/-! # The flow property of an arbitrary composition flow

For a flow `φ` of (e.comp.flow) (`sections/01-statements.tex:235-240`), almost surely
`φ_{r,t} = φ_{s,t} ∘ φ_{r,s}` for all `r ≤ s ≤ t`. At a fixed `(r, s, t, x)` this is the fixed-point
forward flow property `compFlow_flowProperty_ae`; both sides are continuous in `(r, s, t, x)` on
`r ≤ s ≤ t`, so it holds at every point once it holds on a countable dense set.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Almost surely `φ_{r,t} = φ_{s,t} ∘ φ_{r,s}` for all `r ≤ s ≤ t`. -/
theorem IsCompFlow.ae_comp (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q)
    (hg : Continuous g) (hφ : IsCompFlow P W g φ) :
    ∀ᵐ ω ∂P, ∀ r s t : ℝ≥0, r ≤ s → s ≤ t → φ r t ω = φ s t ω ∘ φ r s ω := by
  let T := {p : (ℝ≥0 × ℝ≥0 × ℝ≥0) × EuclideanSpace ℝ (Fin d) // p.1.1 ≤ p.1.2.1 ∧ p.1.2.1 ≤ p.1.2.2}
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense T
  have hD := (ae_ball_iff hDc).2 fun p _ =>
    compFlow_flowProperty_ae hd hQ hW hg (fun s t x _ => hφ.measurable s t x)
      (fun s t hst ω => (hφ.diffeo s t hst ω).1.continuous)
      (fun s t x hst => (hφ.tendsto_euler s t hst x).2) p.2.1 p.2.2 p.1.2
  filter_upwards [hD] with ω hω r s t hrs hst
  have hc {a b : ℝ≥0} (hab : a ≤ b) : Continuous (φ a b ω) := (hφ.diffeo a b hab ω).1.continuous
  have hF : Continuous fun p : T => φ p.1.1.1 p.1.1.2.2 ω p.1.2 :=
    (hφ.continuous ω).comp_continuous (f := fun p : T => (p.1.1.1, p.1.1.2.2, p.1.2))
      (by fun_prop) fun p => p.2.1.trans p.2.2
  have hG : Continuous fun p : T => φ p.1.1.2.1 p.1.1.2.2 ω (φ p.1.1.1 p.1.1.2.1 ω p.1.2) := by
    have h1 : Continuous fun p : T => φ p.1.1.1 p.1.1.2.1 ω p.1.2 :=
      (hφ.continuous ω).comp_continuous (f := fun p : T => (p.1.1.1, p.1.1.2.1, p.1.2))
        (by fun_prop) fun p => p.2.1
    exact (hφ.continuous ω).comp_continuous
      (f := fun p : T => (p.1.1.2.1, p.1.1.2.2, φ p.1.1.1 p.1.1.2.1 ω p.1.2))
      ((by fun_prop : Continuous fun p : T => p.1.1.2.1).prodMk
        ((by fun_prop : Continuous fun p : T => p.1.1.2.2).prodMk h1)) fun p => p.2.2
  funext x
  exact congrFun (Continuous.ext_on hDd hF hG fun p hp => hω p hp)
    (⟨((r, s, t), x), hrs, hst⟩ : T)

end MatrixChaos
