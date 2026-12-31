module

public import AnomalousScaling.Model.Core.Rotation
public import AnomalousScaling.Frozen.Defs.matInner
import AnomalousScaling.FirstOrder.Decoupling.Upper
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # The pair-level test map of the decoupling

For a pair `i`, a design with weights `w` on the tuples `t` and the ambient cells `x`, the map
`Ψ(A) = ⨍_x Σ_t w_t Σ_j U_{x,t,j}ᵗ Θ_{x,t}(U_{x,t}, A)_j` satisfies
`⟨Θ(𝐔, A) : (𝐔 · B)⟩ = ⟨Ψ(A), B⟩` on average (`dcPsi_pairing`), and its growth and Lipschitz
constants are those of `Θ` times first and second moments of `‖U_j‖` (`04:75–79`, `03:84–93`). The
norms inside the proofs are Frobenius norms.
-/

public section

open Homogenization Homogenization.Book.Ch02 AnomalousScaling
open scoped Matrix.Norms.Frobenius

namespace IntermittentField

variable {d : ℕ} {X T : Type*} [Fintype X] [Fintype T] {r : ℕ}

/-- The tuple average of `Σ_j U_jᵗ Θ_j`, with the weights `w` on the tuples. -/
@[expose] noncomputable def dcPsi (w : T → ℝ) (u : Fin r → X → T → Mat d)
    (Θ : X → T → (Fin r → Mat d) × Mat d → Fin r → Mat d) (A : Mat d) : Mat d :=
  (Fintype.card X : ℝ)⁻¹ • ∑ x, ∑ t, w t • ∑ j, matTranspose (u j x t) *
    Θ x t (fun k ↦ u k x t, A) j

theorem dc_matInner_self (A : Mat d) : matInner A A = ‖A‖ ^ 2 := by
  rw [FirstOrder.dec_matInner_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (by positivity)]
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ← sq]

theorem dc_opNorm_le (A : Mat d) : matrixOperatorNorm A ≤ ‖A‖ := by
  refine (matrixOperatorNorm_le_matrixFrobeniusNorm A).trans (le_of_eq ?_)
  rw [matrixFrobeniusNorm, matrixFrobeniusNormSq, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]

theorem dc_norm_tmul_le (A B : Mat d) : ‖matTranspose A * B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (Matrix.frobenius_norm_mul _ _).trans ?_
  rw [matTranspose, Matrix.frobenius_norm_transpose]


private theorem dc_norm_le_sqrt {Θ : Fin r → Mat d} {B : ℝ}
    (h : √(∑ j, matInner (Θ j) (Θ j)) ≤ B) (j : Fin r) : ‖Θ j‖ ≤ B :=
  calc ‖Θ j‖ = √(matInner (Θ j) (Θ j)) := by
        rw [dc_matInner_self, Real.sqrt_sq (norm_nonneg _)]
    _ ≤ √(∑ j, matInner (Θ j) (Θ j)) := Real.sqrt_le_sqrt
        (Finset.single_le_sum (f := fun j ↦ matInner (Θ j) (Θ j))
          (fun j _ ↦ by rw [dc_matInner_self]; positivity) (Finset.mem_univ j))
    _ ≤ B := h

/-- Growth bound of `Ψ`: `‖Ψ(A)‖ ≤ A_Θ ⨍_x Σ_t w_t Σ_j ‖U_{x,t,j}‖`. -/
theorem dcPsi_norm_le {w : T → ℝ} (hw : ∀ t, 0 ≤ w t) (u : Fin r → X → T → Mat d)
    {Θ : X → T → (Fin r → Mat d) × Mat d → Fin r → Mat d} {AΘ : ℝ}
    (hA : ∀ x t p, √(∑ j, matInner (Θ x t p j) (Θ x t p j)) ≤ AΘ) (A : Mat d) :
    ‖dcPsi w u Θ A‖ ≤
      AΘ * ((Fintype.card X : ℝ)⁻¹ * ∑ x, ∑ t, w t * ∑ j, ‖u j x t‖) := by
  unfold dcPsi
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc, mul_comm AΘ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (hw t), mul_comm AΘ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hw t)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  exact (dc_norm_tmul_le _ _).trans (mul_le_mul_of_nonneg_left (dc_norm_le_sqrt (hA x t _) j)
    (norm_nonneg _))

/-- Lipschitz bound of `Ψ`: `‖Ψ(A) − Ψ(A')‖ ≤ L_Θ |A − A'| ⨍_x Σ_t w_t Σ_j ‖U_{x,t,j}‖²`. -/
theorem dcPsi_sub_norm_le {w : T → ℝ} (hw : ∀ t, 0 ≤ w t) (u : Fin r → X → T → Mat d)
    {Θ : X → T → (Fin r → Mat d) × Mat d → Fin r → Mat d} {LΘ : ℝ}
    (hL : ∀ x t U A A', √(∑ j, matInner (Θ x t (U, A) j - Θ x t (U, A') j)
        (Θ x t (U, A) j - Θ x t (U, A') j)) ≤
      LΘ * √(∑ j, matInner (U j) (U j)) * matrixOperatorNorm (A - A')) (A A' : Mat d) :
    ‖dcPsi w u Θ A - dcPsi w u Θ A'‖ ≤
      LΘ * matrixOperatorNorm (A - A') *
        ((Fintype.card X : ℝ)⁻¹ * ∑ x, ∑ t, w t * ∑ j, ‖u j x t‖ ^ 2) := by
  have hsub : dcPsi w u Θ A - dcPsi w u Θ A' = (Fintype.card X : ℝ)⁻¹ • ∑ x, ∑ t, w t •
      ∑ j, matTranspose (u j x t) * (Θ x t (fun k ↦ u k x t, A) j -
        Θ x t (fun k ↦ u k x t, A') j) := by
    simp only [dcPsi, ← smul_sub, ← Finset.sum_sub_distrib, ← smul_sub, Matrix.mul_sub]
  rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (?_ : _ ≤ LΘ * matrixOperatorNorm (A - A') *
    ∑ x, ∑ t, w t * ∑ j, ‖u j x t‖ ^ 2) (by positivity)).trans_eq (mul_left_comm _ _ _)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (hw t), mul_comm (LΘ * _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hw t)
  set Ux : Fin r → Mat d := fun k ↦ u k x t
  set Δ : Fin r → Mat d := fun j ↦ Θ x t (Ux, A) j - Θ x t (Ux, A') j
  have hU : ∀ j, 0 ≤ ‖Ux j‖ := fun j ↦ norm_nonneg _
  have hsq : √(∑ j, matInner (Ux j) (Ux j)) ^ 2 = ∑ j, ‖Ux j‖ ^ 2 := by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ by rw [dc_matInner_self]; positivity)]
    exact Finset.sum_congr rfl fun j _ ↦ dc_matInner_self _
  calc ‖∑ j, matTranspose (u j x t) * Δ j‖
      ≤ ∑ j, ‖Ux j‖ * ‖Δ j‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ dc_norm_tmul_le _ _)
    _ ≤ √(∑ j, ‖Ux j‖ ^ 2) * √(∑ j, ‖Δ j‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = √(∑ j, matInner (Ux j) (Ux j)) * √(∑ j, matInner (Δ j) (Δ j)) := by
        simp only [dc_matInner_self]
    _ ≤ √(∑ j, matInner (Ux j) (Ux j)) *
          (LΘ * √(∑ j, matInner (Ux j) (Ux j)) * matrixOperatorNorm (A - A')) :=
        mul_le_mul_of_nonneg_left (hL x t Ux A A') (Real.sqrt_nonneg _)
    _ = (∑ j, ‖Ux j‖ ^ 2) * (LΘ * matrixOperatorNorm (A - A')) := by
        rw [← hsq]; ring

/-- The pairing of `Ψ(A)` with a test `B` is the design average of the pairings of `Θ` with `U B`. -/
theorem dcPsi_pairing (w : T → ℝ) (u : Fin r → X → T → Mat d)
    (Θ : X → T → (Fin r → Mat d) × Mat d → Fin r → Mat d) (A B : Mat d) :
    matInner (dcPsi w u Θ A) B = (Fintype.card X : ℝ)⁻¹ * ∑ x, ∑ t, w t *
      ∑ j, matInner (Θ x t (fun k ↦ u k x t, A) j) (u j x t * B) := by
  simp only [dcPsi, matInner, matTranspose, Matrix.transpose_smul, Matrix.transpose_sum,
    Matrix.smul_mul, Finset.sum_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
    Finset.mul_sum, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- A vanishing bound on `Θ` makes `Ψ` vanish. -/
theorem dcPsi_eq_zero {w : T → ℝ} (hw : ∀ t, 0 ≤ w t) (u : Fin r → X → T → Mat d)
    {Θ : X → T → (Fin r → Mat d) × Mat d → Fin r → Mat d}
    (hA : ∀ x t p, √(∑ j, matInner (Θ x t p j) (Θ x t p j)) ≤ 0) (A : Mat d) :
    dcPsi w u Θ A = 0 :=
  norm_le_zero_iff.1 ((dcPsi_norm_le hw u hA A).trans_eq (zero_mul _))

/-- `Ψ(A)` is measurable when the cell matrices and the values of `Θ` are. -/
theorem measurable_dcPsi {Z : Type*} [MeasurableSpace Z] (w : T → ℝ) (u : Z → Fin r → X → T → Mat d)
    (Θ : Z → X → T → (Fin r → Mat d) × Mat d → Fin r → Mat d) (A : Mat d)
    (hu : ∀ k x t a b, Measurable fun z ↦ u z k x t a b)
    (hΘ : ∀ x t j a b, Measurable fun z ↦ Θ z x t (fun k ↦ u z k x t, A) j a b) :
    Measurable fun z ↦ dcPsi w (u z) (Θ z) A := by
  refine Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ ?_
  simp only [dcPsi, matTranspose, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.transpose_apply, smul_eq_mul]
  refine Measurable.const_mul (Finset.measurable_sum _ fun x _ ↦ Finset.measurable_sum _ fun t _ ↦
    Measurable.const_mul (Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun c _ ↦ ?_) _) _
  exact (hu j x t c a).mul (hΘ x t j c b)

end IntermittentField
