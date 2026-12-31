module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Model.Core.Solution
public import Homogenization.Geometry.TriadicCube
public import Homogenization.Sobolev.H1.Definitions
import AnomalousScaling.Fresh.InnerBound.Flux
import AnomalousScaling.Fresh.InnerBound.Solution

/-!
# Off-centre cells for the solution on a cube

Two inputs of the proof of Lemma `l.fr.inner` (`sections/06-fresh.tex:224-226`) for a cell `c + □_k`
which is not centred in `□_l`: the solution `F(x + □_l, ξ, 0; a)` equals `ℓ_ξ + w` with
`w ∈ H¹₀(□_l)` also pointwise almost everywhere on the gradient, and the mean gradient of `w`
over the cell is bounded by the faces.
-/

public section

open MeasureTheory Homogenization
open DivergenceFormProcess.Form

namespace AnomalousScaling.Exports

variable {d : ℕ}

/-- **The solution on a cube** (`06-fresh.tex:224`): `F(x + □_l, ξ, 0; a) = ℓ_ξ + w` with
`w ∈ H¹₀(□_l)` solving the equation with the field `a(· + x)`, and the gradient of the solution,
translated back to `□_l`, equals `ξ + ∇w` almost everywhere. -/
theorem exists_innerCells_solution_ae [NeZero d] (l : ℤ) (x : Vec d) {a : CoeffField d}
    (ha : IsUniformlyElliptic (cube x l) a) (ξ : Vec d) :
    ∃ w : H10Function (openCubeSet (originCube d l)),
      (∀ φ : H10Function (openCubeSet (originCube d l)),
        ∫ y in openCubeSet (originCube d l),
          vecDot (matVecMul (a (y + x)) (ξ + w.toH1Function.grad y))
            (φ.toH1Function.grad y) = 0) ∧
      ∀ᵐ y ∂volume.restrict (openCubeSet (originCube d l)),
        solutionGrad (cube x l) (cube_isDomain x l) a ha ξ 0 (y + x) =
          ξ + w.toH1Function.grad y :=
  exists_frInner_solution_ae l x ha ξ

/-- **The faces of an off-centre cell** (`06-fresh.tex:226`): if `w ∈ H¹₀(□_l)` and `|w| ≤ M` a.e.,
then for every cell `c + □_k ⊆ □_l`, `k ≤ l`, the integral of `∂ᵢw` over the cell is at most `2M`
times the area `3^{k(d-1)}` of a face. -/
theorem innerCells_abs_setIntegral_grad_le {k l : ℤ} (hkl : k ≤ l) {c : Vec d}
    (hc : cube c k ⊆ openCubeSet (originCube d l))
    (w : H10Function (openCubeSet (originCube d l))) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ᵐ y ∂volume.restrict (openCubeSet (originCube d l)), |w.toH1Function.toFun y| ≤ M)
    (i : Fin d) :
    |∫ y in cube c k, w.toH1Function.grad y i| ≤ 2 * M * ((3 : ℝ) ^ k) ^ (d - 1) :=
  frInner_abs_setIntegral_grad_le_cube hkl hc w hM hw i

end AnomalousScaling.Exports
