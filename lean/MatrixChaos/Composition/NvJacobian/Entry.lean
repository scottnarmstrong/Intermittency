module

public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.jacobian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! # The transposed Jacobian of the composition noise at a point

`nvJac W x u ω` is `(D W_u(x))ᵗ`, the driver of Theorem 3.6(i) (`sections/01-statements.tex:296`).
Its `(k, l)` entry is the directional derivative `∂_k (W_u)_l (x)`.
-/

public section

open MeasureTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*}

/-- The transposed Jacobian `(D W_u(x))ᵗ` of the noise at the point `x`. -/
@[expose] noncomputable def nvJac
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (u : ℝ≥0) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  (jacobian (fun y => (W u ω y : Fin d → ℝ)) x)ᵀ

/-- `nvJac` as an element of the normed space `Fin d → Fin d → ℝ` (sup norm), for Kolmogorov. -/
@[expose] noncomputable def nvJacE
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (u : ℝ≥0) (ω : Ω) : Fin d → Fin d → ℝ :=
  nvJac W x u ω

/-- The `(k, l)` entry of the transposed Jacobian is the `l`th component of `Df(x) e_k`. -/
theorem nvJac_apply_fderiv (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (k l : Fin d) :
    (jacobian (fun y => (f y : Fin d → ℝ)) x)ᵀ k l =
      fderiv ℝ f x (EuclideanSpace.single k 1) l := by
  have h : (fun y => (f y : Fin d → ℝ)) = EuclideanSpace.equiv (Fin d) ℝ ∘ f := rfl
  rw [Matrix.transpose_apply, jacobian, h, ContinuousLinearEquiv.comp_fderiv]
  rfl

/-- The entries of `nvJac` are first-order jets of the coordinate fields. -/
theorem nvJac_apply {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : Differentiable ℝ f) (x : EuclideanSpace ℝ (Fin d)) (k l : Fin d) :
    (jacobian (fun y => (f y : Fin d → ℝ)) x)ᵀ k l =
      iteratedFDeriv ℝ 1 (fun z => f z l) x (fun _ => EuclideanSpace.single k 1) := by
  have h2 : (fun z => f z l) = EuclideanSpace.proj l ∘ f := rfl
  rw [nvJac_apply_fderiv, iteratedFDeriv_one_apply, h2,
    ((EuclideanSpace.proj l).hasFDerivAt.comp x (hf x).hasFDerivAt).fderiv]
  rfl

end MatrixChaos
