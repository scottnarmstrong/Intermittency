module

public import SpontaneousStochasticity.Smoothrate.Cells
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # The finite-rank orthogonal projection and its matrix estimate -/

public section

namespace SpontaneousStochasticity.Smoothrate

open Homogenization MeasureTheory Resolvent Set
open Interfaces.Smoothrate
open DivergenceFormProcess.Form.ZeroTraceSobolev
open scoped BigOperators

/-- The subspace spanned by the normalized indicators of the depth-`ell` cells. -/
@[expose] noncomputable def smoothrateCellSpan (d : ℕ) (M : ℕ+) (ell : ℕ) :
    Submodule ℝ (ScalarL2 (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ)))) :=
  Submodule.span ℝ (range (operatorCellIndicator M ell))

noncomputable instance instFiniteDimensionalSmoothrateCellSpan (d : ℕ) (M : ℕ+) (ell : ℕ) :
    FiniteDimensional ℝ (smoothrateCellSpan d M ell) :=
  FiniteDimensional.span_of_finite ℝ (finite_range _)

/-- The orthogonal projection onto the functions constant on each of the cells. -/
@[expose] noncomputable def smoothrateProjection (d : ℕ) (M : ℕ+) (ell : ℕ) :
    ScalarL2 (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ))) →L[ℝ]
      ScalarL2 (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ))) :=
  (smoothrateCellSpan d M ell).starProjection

theorem norm_smoothrateProjection_le (d : ℕ) (M : ℕ+) (ell : ℕ) :
    ‖smoothrateProjection d M ell‖ ≤ 1 :=
  (smoothrateCellSpan d M ell).starProjection_norm_le

theorem adjoint_smoothrateProjection (d : ℕ) (M : ℕ+) (ell : ℕ) :
    ContinuousLinearMap.adjoint (smoothrateProjection d M ell) = smoothrateProjection d M ell := by
  ext f : 1
  apply ext_inner_right ℝ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact ((smoothrateCellSpan d M ell).inner_starProjection_left_eq_right f g).symm

/-- The projection is the finite sum of its normalized indicator coefficients. -/
theorem smoothrateProjection_apply (d : ℕ) (M : ℕ+) (ell : ℕ)
    (w : ScalarL2 (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ)))) :
    smoothrateProjection d M ell w =
      ∑ n : Fin d → Fin (3 ^ ell), inner ℝ (operatorCellIndicator M ell n) w •
        operatorCellIndicator M ell n := by
  let e := operatorCellIndicator (d := d) M ell
  let l := fun i => inner ℝ (e i) w
  have he := orthonormal_operatorCellIndicator (d := d) M ell
  apply (smoothrateCellSpan d M ell).eq_starProjection_of_mem_of_inner_eq_zero
  · exact (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨l, rfl⟩
  · intro y hy
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hy
    change inner ℝ (w - ∑ i, l i • e i) (∑ i, c i • e i) = 0
    rw [inner_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [inner_smul_right, real_inner_comm, inner_sub_right, he.inner_right_fintype l i]
    rw [show inner ℝ (e i) w = l i from rfl, sub_self, mul_zero]

private theorem norm_operator_matrix_compression {X I : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [Fintype I]
    (e : I → X) (he : Orthonormal ℝ e) (P T : X →L[ℝ] X)
    (hP : ∀ w, P w = ∑ n, inner ℝ (e n) w • e n) :
    ‖P * T * P‖ ≤ ∑ a, ∑ b, |inner ℝ (e a) (T (e b))| := by
  classical
  have hnonneg : 0 ≤ ∑ a, ∑ b, |inner ℝ (e a) (T (e b))| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ hnonneg fun w => ?_
  have hcoef (n) : |inner ℝ (e n) w| ≤ ‖w‖ := by
    simpa only [Real.norm_eq_abs, he.norm_eq_one n, one_mul] using norm_inner_le_norm (𝕜 := ℝ) (e n) w
  have hentry (a) : inner ℝ (e a) (T (P w)) =
      ∑ b, inner ℝ (e b) w * inner ℝ (e a) (T (e b)) := by
    rw [hP, map_sum, inner_sum]
    simp only [map_smul, inner_smul_right]
  change ‖P (T (P w))‖ ≤ _
  rw [hP (T (P w)), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_smul, he.norm_eq_one, mul_one, Real.norm_eq_abs, hentry, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul, mul_comm |inner ℝ (e b) w|]
  exact mul_le_mul_of_nonneg_left (hcoef b) (abs_nonneg _)

/-- The compressed operator norm is at most the sum of the absolute matrix entries. -/
theorem norm_smoothrate_compression {d : ℕ} (M : ℕ+) (ell : ℕ)
    (T : ScalarL2 (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ))) →L[ℝ]
      ScalarL2 (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ)))) :
    ‖smoothrateProjection d M ell * T * smoothrateProjection d M ell‖ ≤
      ∑ a : Fin d → Fin (3 ^ ell), ∑ b : Fin d → Fin (3 ^ ell),
        |inner ℝ (operatorCellIndicator M ell a) (T (operatorCellIndicator M ell b))| :=
  norm_operator_matrix_compression _ (orthonormal_operatorCellIndicator M ell) _ T
    (smoothrateProjection_apply d M ell)

end SpontaneousStochasticity.Smoothrate
