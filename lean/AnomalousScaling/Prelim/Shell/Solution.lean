module

public import AnomalousScaling.Model.Core.Solution
public import Homogenization.Sobolev.Foundations.AxisCube
import Homogenization.Sobolev.L2Ambient
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Dirichlet solution with identity coefficient

The gradient of the existing AZ solution depends linearly and contractively
on the forcing in the Euclidean vector `L²` norm.
-/

public section

open Homogenization MeasureTheory DivergenceFormProcess.Form
open scoped ENNReal RealInnerProductSpace

namespace AnomalousScaling.Prelim.Shell

variable {d : ℕ} {U : Set (Vec d)}

private theorem laplace_inner {F G : HilbertVectorL2 U} :
    ⟪F, G⟫ = ∫ x in U, vecDot (hilbertVectorL2ToVectorL2 F x) (hilbertVectorL2ToVectorL2 G x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_hilbertVectorL2ToVectorL2 F, coeFn_hilbertVectorL2ToVectorL2 G]
    with x hF hG
  rw [hF, hG, HilbertVec.inner_def]

private theorem laplace_isWeakSolution_iff (f : HilbertVectorL2 U) (w : ZeroTraceSobolev U) :
    IsWeakSolution U (fun _ ↦ 1) 0 (hilbertVectorL2ToVectorL2 f) w ↔
      ∀ v : ZeroTraceSobolev U, ⟪ZeroTraceSobolev.gradient w, ZeroTraceSobolev.gradient v⟫
        = -⟪f, ZeroTraceSobolev.gradient v⟫ := by
  unfold IsWeakSolution
  simp only [zero_add, show ∀ y : Vec d, matVecMul (1 : Mat d) y = y from Matrix.one_mulVec]
  simp only [laplace_inner]

variable [NeZero d]

/-- For identity coefficient and zero boundary datum, AZ's weak solution
satisfies the weak equation in the Euclidean `L²` inner product. -/
theorem solutionZeroTrace_id_inner
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (aId : IsUniformlyElliptic U (fun _ ↦ 1)) (f : HilbertVectorL2 U) (v : ZeroTraceSobolev U) :
    ⟪ZeroTraceSobolev.gradient
      (solutionZeroTrace U hU (fun _ ↦ 1) aId 0 (hilbertVectorL2ToVectorL2 f)),
      ZeroTraceSobolev.gradient v⟫ = -⟪f, ZeroTraceSobolev.gradient v⟫ :=
  (laplace_isWeakSolution_iff _ _).1 ((eq_solution_iff U hU (fun _ ↦ 1) aId 0 _ _).1 rfl) v

/-- The gradient of the Dirichlet solution with identity coefficient and zero
boundary value is a continuous linear function of the Euclidean `L²` forcing,
with operator norm at most one. -/
theorem exists_solutionZeroTrace_id_gradientCLM
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (aId : IsUniformlyElliptic U (fun _ ↦ 1)) :
    ∃ T : HilbertVectorL2 U →L[ℝ] HilbertVectorL2 U, ‖T‖ ≤ 1 ∧
      ∀ f : HilbertVectorL2 U, T f = ZeroTraceSobolev.gradient
        (solutionZeroTrace U hU (fun _ ↦ 1) aId 0 (hilbertVectorL2ToVectorL2 f)) := by
  let w := fun f : HilbertVectorL2 U ↦
    solutionZeroTrace U hU (fun _ ↦ 1) aId 0 (hilbertVectorL2ToVectorL2 f)
  let D := ZeroTraceSobolev.gradient (U := U)
  have he (f : HilbertVectorL2 U) (v : ZeroTraceSobolev U) :
      ⟪D (w f), D v⟫ = -⟪f, D v⟫ := solutionZeroTrace_id_inner hU aId f v
  have hw (f : HilbertVectorL2 U) (v : ZeroTraceSobolev U)
      (hv : ∀ t : ZeroTraceSobolev U, ⟪D v, D t⟫ = -⟪f, D t⟫) : v = w f :=
    (eq_solution_iff U hU (fun _ ↦ 1) aId 0 _ v).2 ((laplace_isWeakSolution_iff f v).2 hv)
  let T : HilbertVectorL2 U →ₗ[ℝ] HilbertVectorL2 U :=
    { toFun := fun f ↦ D (w f)
      map_add' := fun f g ↦ by
        have h := hw (f + g) (w f + w g) fun t ↦ by
          simp only [map_add, inner_add_left, he, neg_add_rev, add_comm]
        rw [← h, map_add]
      map_smul' := fun t f ↦ by
        have h := hw (t • f) (t • w f) fun v ↦ by
          simp only [map_smul, real_inner_smul_left, he, mul_neg]
        rw [← h, map_smul, RingHom.id_apply] }
  have hb (f : HilbertVectorL2 U) : ‖T f‖ ≤ 1 * ‖f‖ := by
    change ‖D (w f)‖ ≤ 1 * ‖f‖
    have hh := he f (w f)
    rw [real_inner_self_eq_norm_sq] at hh
    by_cases hz : ‖D (w f)‖ = 0
    · rw [hz]; positivity
    have hpos : 0 < ‖D (w f)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    rw [one_mul]
    apply (mul_le_mul_iff_of_pos_left hpos).1
    calc
      ‖D (w f)‖ * ‖D (w f)‖ = -⟪f, D (w f)⟫ := (pow_two _).symm.trans hh
      _ ≤ |⟪f, D (w f)⟫| := neg_le_abs _
      _ ≤ ‖f‖ * ‖D (w f)‖ := abs_real_inner_le_norm _ _
      _ = ‖D (w f)‖ * ‖f‖ := mul_comm _ _
  exact ⟨T.mkContinuous 1 hb, T.mkContinuous_norm_le zero_le_one hb, fun _ ↦ rfl⟩

end AnomalousScaling.Prelim.Shell
