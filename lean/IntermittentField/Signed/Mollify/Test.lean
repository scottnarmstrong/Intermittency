module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import SpontaneousStochasticity.Frozen.Defs.HasSobolevNormLE
import Mathlib.Topology.Algebra.Support

/-!
# Bounded linear functionals on the test functions supported in `O`

`SgmolTest O` is the real vector space of smooth compactly supported `f : ℝ^d → ℝ` with `tsupport f ⊆ O`.
`SgmolBounded s O T` says that `T` is a real-linear functional on it, bounded by a multiple of the `H^s` norm
(SS's `HasSobolevNormLE s`): `T` extends to `H^{-s}`-distributions acting on `H^s`
(`sections/07-inviscid.tex:195`, where `⟨j_a, ψ⟩` is such a functional of `ψ`).
-/

public section

namespace IntermittentField

variable {d : ℕ}

/-- Smooth functions with compact support in `O`. -/
@[expose] def SgmolTest (O : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ O}

/-- `T` is real-linear on `SgmolTest O` and bounded by a constant times the `H^s` norm. -/
@[expose] def SgmolBounded (s : ℝ) (O : Set (EuclideanSpace ℝ (Fin d)))
    (T : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ) : Prop :=
  (∀ f ∈ SgmolTest O, ∀ g ∈ SgmolTest O, ∀ a b : ℝ, T (a • f + b • g) = a * T f + b * T g) ∧
    ∃ C : ℝ, ∀ f ∈ SgmolTest O, ∀ M : ℝ,
      SpontaneousStochasticity.HasSobolevNormLE s
        (fun y : Homogenization.Vec d ↦ f (WithLp.toLp 2 y)) M → |T f| ≤ C * M

/-- `SgmolTest O` is closed under real-linear combinations. -/
theorem SgmolTest.comb {O : Set (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ SgmolTest O) (hg : g ∈ SgmolTest O) (a b : ℝ) : a • f + b • g ∈ SgmolTest O := by
  refine ⟨ContDiff.add (contDiff_const.smul hf.1) (contDiff_const.smul hg.1), ?_, ?_⟩
  · exact HasCompactSupport.add (hf.2.1.smul_left (f := fun _ ↦ a)) (hg.2.1.smul_left (f := fun _ ↦ b))
  · refine (tsupport_add _ _).trans (Set.union_subset ?_ ?_)
    · exact (tsupport_smul_subset_right (fun _ : EuclideanSpace ℝ (Fin d) ↦ a) f).trans hf.2.2
    · exact (tsupport_smul_subset_right (fun _ : EuclideanSpace ℝ (Fin d) ↦ b) g).trans hg.2.2

end IntermittentField
