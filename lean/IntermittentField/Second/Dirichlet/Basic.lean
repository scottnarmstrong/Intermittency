module

public import IntermittentField.Frozen.Defs.shellResponseGrad
public import AnomalousScaling.Prelim.Shell.Solution
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-! # The Dirichlet operator `𝓡` with `a = I` on the unit cube

`sections/10-second.tex:3-9` and `01-statements.tex:411-418`.
Basic API of `shellResponseGrad F = ∇𝓡F`: the datum `l2OnUnitCube F` and the weak form of the solution.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form AnomalousScaling
open scoped RealInnerProductSpace

namespace IntermittentField

noncomputable section

variable {d : ℕ} [NeZero d]

/-- The `H¹₀(D)` solution of `−Δ w = ∇·g` in `D = (−1/2,1/2)^d`, i.e. `𝓡 g`, as an element of AZ's
`ZeroTraceSobolev`. -/
abbrev sodirSol (g : VectorL2 (cube (0 : Vec d) 0)) : ZeroTraceSobolev (cube (0 : Vec d) 0) :=
  solutionZeroTrace (cube 0 0) (cube_isDomain 0 0) (fun _ ↦ (1 : ℝ) • (1 : Mat d))
    (const_isUniformlyElliptic one_pos _) 0 g

/-- The gradient of an element of `H¹₀(D)` as a function. -/
abbrev sodirGrad (v : ZeroTraceSobolev (cube (0 : Vec d) 0)) : Vec d → Vec d :=
  hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v)

/-- `shellResponseGrad F` is the gradient of `sodirSol (l2OnUnitCube F)`. -/
theorem sodir_eq_grad (F : Vec d → Vec d) :
    shellResponseGrad F = sodirGrad (sodirSol (l2OnUnitCube F)) := by
  funext x
  simp only [shellResponseGrad, solutionGrad, sodirGrad, zero_add]

/-- The weak form of `w = 𝓡 g`: `∫_D ∇w · ∇v = −∫_D g · ∇v` for every `v ∈ H¹₀(D)`, and `w` is
the only element of `H¹₀(D)` with this property. -/
theorem sodir_eq_iff (g : VectorL2 (cube (0 : Vec d) 0)) (w : ZeroTraceSobolev (cube (0 : Vec d) 0)) :
    w = sodirSol g ↔ ∀ v : ZeroTraceSobolev (cube (0 : Vec d) 0),
      ∫ x in cube (0 : Vec d) 0, vecDot (sodirGrad w x) (sodirGrad v x) =
        -∫ x in cube (0 : Vec d) 0, vecDot (g x) (sodirGrad v x) := by
  have h1 (y : Vec d) : matVecMul ((1 : ℝ) • (1 : Mat d)) y = y := by rw [one_smul]; exact Matrix.one_mulVec y
  rw [eq_solution_iff]
  simp only [IsWeakSolution, zero_add, h1, sodirGrad]

omit [NeZero d] in
/-- The `L²(D; ℝ^d)` inner product of Hilbert-vector fields, as an integral. -/
theorem sodir_inner (f h : HilbertVectorL2 (cube (0 : Vec d) 0)) :
    ⟪f, h⟫ = ∫ x in cube (0 : Vec d) 0,
      vecDot (hilbertVectorL2ToVectorL2 f x) (hilbertVectorL2ToVectorL2 h x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_hilbertVectorL2ToVectorL2 f, coeFn_hilbertVectorL2ToVectorL2 h]
    with x hf hh
  rw [hf, hh, HilbertVec.inner_def]

/-- The weak form of `sodirSol`, in the Hilbert inner product. -/
theorem sodir_eq_iff_inner (g : VectorL2 (cube (0 : Vec d) 0))
    (w : ZeroTraceSobolev (cube (0 : Vec d) 0)) :
    w = sodirSol g ↔ ∀ v : ZeroTraceSobolev (cube (0 : Vec d) 0),
      ⟪ZeroTraceSobolev.gradient w, ZeroTraceSobolev.gradient v⟫ =
        -⟪vectorL2ToHilbertVectorL2 g, ZeroTraceSobolev.gradient v⟫ := by
  rw [sodir_eq_iff]
  simp only [sodir_inner, hilbertVectorL2ToVectorL2_vectorL2ToHilbertVectorL2, sodirGrad]

/-- `𝓡` is additive. -/
theorem sodirSol_add (g h : VectorL2 (cube (0 : Vec d) 0)) :
    sodirSol (g + h) = sodirSol g + sodirSol h := by
  symm
  rw [sodir_eq_iff_inner]
  intro v
  have h1 := (sodir_eq_iff_inner g _).1 rfl v
  have h2 := (sodir_eq_iff_inner h _).1 rfl v
  rw [map_add, inner_add_left, h1, h2, map_add, inner_add_left]
  ring

/-- `𝓡` is homogeneous. -/
theorem sodirSol_smul (c : ℝ) (g : VectorL2 (cube (0 : Vec d) 0)) :
    sodirSol (c • g) = c • sodirSol g := by
  symm
  rw [sodir_eq_iff_inner]
  intro v
  have h1 := (sodir_eq_iff_inner g _).1 rfl v
  rw [map_smul, real_inner_smul_left, h1, map_smul, real_inner_smul_left]
  ring

/-- Energy bound: `‖∇𝓡g‖_{L²(D)} ≤ ‖g‖_{L²(D)}` (Hilbert norm). -/
theorem sodir_norm_gradient_le (g : VectorL2 (cube (0 : Vec d) 0)) :
    ‖ZeroTraceSobolev.gradient (sodirSol g)‖ ≤ ‖vectorL2ToHilbertVectorL2 g‖ := by
  have hh := (sodir_eq_iff_inner g _).1 rfl (sodirSol g)
  rw [real_inner_self_eq_norm_sq] at hh
  by_contra hlt
  replace hlt := not_le.1 hlt
  have hpos : 0 < ‖ZeroTraceSobolev.gradient (sodirSol g)‖ := lt_of_le_of_lt (norm_nonneg _) hlt
  nlinarith [neg_le_abs ⟪vectorL2ToHilbertVectorL2 g, ZeroTraceSobolev.gradient (sodirSol g)⟫,
    abs_real_inner_le_norm (vectorL2ToHilbertVectorL2 g) (ZeroTraceSobolev.gradient (sodirSol g))]

end

end IntermittentField
