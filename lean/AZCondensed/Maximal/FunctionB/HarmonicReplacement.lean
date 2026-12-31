module

public import AZCondensed.Prelim.DirichletMap.Boundary
public import AZCondensed.Frozen.Defs.cube
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section4.Support.NormalizedL2
public import AZCondensed.Model.Basic.Domains
import AZCondensed.Prelim.Cubes.Geometry
import Homogenization.Sobolev.H1.Algebra.H10Function

/-! # Harmonic replacement on a translated cube. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AZCondensed.Maximal

variable {d : ℕ}

theorem cube_isUniformlyElliptic_identity (x : Vec d) (i : ℤ) :
    IsUniformlyElliptic (cube x i) (fun _ ↦ (1 : Mat d)) := by
  refine ⟨fun a b ↦ memLp_top_const ((1 : Mat d) a b), 1, one_pos, ?_⟩
  exact Filter.Eventually.of_forall fun _ ζ ↦ by
    change 1 * vecNormSq ζ ≤ vecDot ζ ((1 : Mat d).mulVec ζ)
    rw [Matrix.one_mulVec, one_mul]
    exact le_rfl

/-- The harmonic extension of Sobolev boundary data on a cube, as an a.e.
representative. The zero-trace correction solves the equation with force ∇w. -/
@[expose] noncomputable def localHarmonicReplacement [NeZero d] (x : Vec d) (i : ℤ)
    (w : H1Function (cube x i)) : Vec d → ℝ :=
  let Q := cube x i
  let hQ := Model.cube_isDomain x i
  let a : CoeffField d := fun _ ↦ 1
  let g := (DirichletMap.memVectorL2_coeff_mul (cube_isUniformlyElliptic_identity x i)
    w.grad_memVectorL2).toLp (fun y ↦ matVecMul (a y) (w.grad y))
  fun y ↦ w y + solutionFun Q ⟨hQ.1, hQ.2.1⟩ a (cube_isUniformlyElliptic_identity x i) 0 g y

/-- The scale-normalized distance to the harmonic extension. -/
@[expose] noncomputable def localHarmonicResidual [NeZero d] (x : Vec d) (i : ℤ)
    (w : H1Function (cube x i)) : ℝ :=
  (3 : ℝ) ^ (-i) * normalizedL2On (cube x i) (fun y ↦ w y - localHarmonicReplacement x i w y)

/-- Section 7 (harmonic replacement). The harmonic extension solves the weak Laplace equation and
has the same trace as the given Sobolev datum. -/
theorem localHarmonicReplacement_spec [NeZero d] (x : Vec d) (i : ℤ)
    (w : H1Function (cube x i)) :
    ∃ v : H1Function (cube x i), IsWeaklyHarmonicOn (cube x i) v ∧
      HasZeroTraceDifferenceOn (cube x i) w v ∧
      v.toFun =ᵐ[volume.restrict (cube x i)] localHarmonicReplacement x i w := by
  have hQ : IsOpenBoundedConvexDomain (cube x i) := by
    refine ⟨(Model.cube_isDomain x i).1, (Model.cube_isDomain x i).2.1.isBoundedDomain, ?_⟩
    rw [Prelim.cube_eq_axisCube]
    exact convex_axisCube _ _
  obtain ⟨v, ⟨z, hz⟩, hv⟩ := DirichletMap.exists_harmonic_boundary_correction hQ
    (cube_isUniformlyElliptic_identity x i) w
  refine ⟨v.toH1, ?_, ?_, hv⟩
  · intro φ
    have h := v.isHarmonic.2 φ
    simpa only [show ∀ y, matVecMul (1 : Mat d) (v.toH1.grad y) = v.toH1.grad y
      from fun y ↦ Matrix.one_mulVec _] using h
  · refine ⟨-z, ?_, ?_⟩
    · intro y
      rw [hz, H1Function.add_toFun]
      change w y = w y + z.toH1Function y + (-z).toH1Function y
      change w y = w y + z.toH1Function y + ((-1 : ℝ) • z.toH1Function).toFun y
      rw [H1Function.smul_toFun]
      simp
    · intro y
      rw [hz, H1Function.add_grad]
      change w.grad y = w.grad y + z.toH1Function.grad y + ((-1 : ℝ) • z.toH1Function).grad y
      rw [H1Function.smul_grad]
      simp

end AZCondensed.Maximal
