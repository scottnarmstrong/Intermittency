module

public import SpontaneousStochasticity.Frozen.Defs.OpenCube
public import Algsuperdiff.Assumptions.ShellField.J2Observable
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The two scaled derivative sizes of a smooth skew perturbation -/

public section

namespace SpontaneousStochasticity.Perturb

open Homogenization Homogenization.Book.Ch02 Set Algsuperdiff.Frozen.Assumptions
open scoped Matrix.Norms.Elementwise

variable {d : ℕ}

/-- The induced Euclidean supremum norm of the matrix derivative. -/
@[expose] noncomputable def perturbDerivSize (U : Set (Vec d))
    (D : Vec d → ShellField.MatrixDerivative d) : ℝ :=
  sSup (insert 0 {t | ∃ x ∈ U, t = ShellField.matrixDerivativeNorm (D x)})

/-- The induced Euclidean Lipschitz seminorm of the first derivative.
On a convex cube this is the essential supremum of the weak second derivative. -/
@[expose] noncomputable def perturbDerivLip (U : Set (Vec d))
    (D : Vec d → ShellField.MatrixDerivative d) : ℝ :=
  sSup (insert 0 {t | ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧
    t = ShellField.matrixDerivativeNorm (D x - D y) / vecNorm (x - y)})

/-- The size in the skew perturbation estimate. Set `s` to the running
diffusivity at cutoff `m`. The closed-cube derivative agrees with the
ordinary derivative at interior points. -/
@[expose] noncomputable def perturbSize (m : ℤ) (z : Vec d) (s : ℝ)
    (h : Vec d → Mat d) : ℝ :=
  let U := openCube z ((3 : ℝ) ^ (m + 2))
  let D := fderivWithin ℝ h (closure U)
  s⁻¹ * ((3 : ℝ) ^ m * perturbDerivSize U D +
    (3 : ℝ) ^ (2 * m) * perturbDerivLip U D)

private theorem perturb_deriv_values_bdd {z : Vec d} {r : ℝ} (hr : 0 < r)
    {D : Vec d → ShellField.MatrixDerivative d}
    (hD : ContinuousOn D (closure (openCube z r))) :
    BddAbove (insert (0 : ℝ) {t | ∃ x ∈ openCube z r, t = ShellField.matrixDerivativeNorm (D x)}) := by
  have hc : IsCompact (closure (openCube z r)) := by
    rw [SpontaneousStochasticity.Classical.closure_openCube_eq_supClosedBall z hr]
    exact isCompact_closedBall _ _
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn
    (ShellField.matrixDerivativeNorm_continuous.comp_continuousOn hD)
  refine ⟨max 0 B, ?_⟩
  rintro t (rfl | ⟨x, hx, rfl⟩)
  · exact le_max_left _ _
  · exact (le_abs_self _).trans ((hB x (subset_closure hx)).trans (le_max_right _ _))

private theorem perturb_deriv_quotients_bdd {U : Set (Vec d)}
    {D : Vec d → ShellField.MatrixDerivative d} {L : ℝ} (hL : 0 ≤ L)
    (hD : ∀ x ∈ U, ∀ y ∈ U,
      ShellField.matrixDerivativeNorm (D x - D y) ≤ L * vecNorm (x - y)) :
    BddAbove (insert (0 : ℝ) {t | ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧
      t = ShellField.matrixDerivativeNorm (D x - D y) / vecNorm (x - y)}) := by
  refine ⟨L, ?_⟩
  rintro t (rfl | ⟨x, hx, y, hy, hxy, rfl⟩)
  · exact hL
  · have hpos : 0 < vecNorm (x - y) :=
      (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)).trans_le (ShellField.norm_vec_le_vecNorm _)
    exact (div_le_iff₀ hpos).mpr (hD x hx y hy)

/-- Both derivative sizes bound their corresponding pointwise quantities
on the cube. -/
theorem perturb_deriv_bounds {z : Vec d} {r : ℝ} (hr : 0 < r)
    {D : Vec d → ShellField.MatrixDerivative d} {L : ℝ} (hL : 0 ≤ L)
    (hD : ContinuousOn D (closure (openCube z r)))
    (hLip : ∀ x ∈ openCube z r, ∀ y ∈ openCube z r,
      ShellField.matrixDerivativeNorm (D x - D y) ≤ L * vecNorm (x - y)) :
    let U := openCube z r
    0 ≤ perturbDerivSize U D ∧ 0 ≤ perturbDerivLip U D ∧
      (∀ x ∈ U, ShellField.matrixDerivativeNorm (D x) ≤ perturbDerivSize U D) ∧
      ∀ x ∈ U, ∀ y ∈ U,
        ShellField.matrixDerivativeNorm (D x - D y) ≤ perturbDerivLip U D * vecNorm (x - y) := by
  intro U
  have hVal := perturb_deriv_values_bdd hr hD
  have hQuot := perturb_deriv_quotients_bdd hL hLip
  refine ⟨le_csSup hVal (mem_insert _ _), le_csSup hQuot (mem_insert _ _),
    fun x hx => le_csSup hVal (mem_insert_of_mem _ ⟨x, hx, rfl⟩), ?_⟩
  intro x hx y hy
  rcases eq_or_ne x y with rfl | hxy
  · have hz : ShellField.matrixDerivativeNorm (0 : ShellField.MatrixDerivative d) = 0 :=
      le_antisymm (by simpa using
        ShellField.matrixDerivativeNorm_le_sq_mul_norm (0 : ShellField.MatrixDerivative d))
        (ShellField.matrixDerivativeNorm_nonneg _)
    simp [hz, vecNorm]
  · have hpos : 0 < vecNorm (x - y) :=
      (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)).trans_le (ShellField.norm_vec_le_vecNorm _)
    exact (div_le_iff₀ hpos).mp (le_csSup hQuot
      (mem_insert_of_mem _ ⟨x, hx, y, hy, hxy, rfl⟩))

end SpontaneousStochasticity.Perturb
