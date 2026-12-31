module

public import MatrixChaos.Spectra.Flow
import MatrixChaos.Spectra.QR.Algebra
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! # Measurability and orthogonal invariance of the QR observables -/

public section

open MeasureTheory Matrix InnerProductSpace

namespace MatrixChaos

variable {d : ℕ}

/-- An everywhere invertible, measurable matrix-valued map has a measurable QR frame. -/
theorem measurable_qrFrame {α : Type*} [MeasurableSpace α] {G : α → Matrix (Fin d) (Fin d) ℝ}
    (hGm : Measurable G) (hG : ∀ a, (G a).det ≠ 0) :
    Measurable (fun a => qrFrame (G a) (hG a)) := by
  classical
  let f (a : α) (j : Fin d) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ((G a).col j)
  have hf (j : Fin d) : Measurable (fun a => f a j) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable.comp (measurable_pi_iff.mpr fun i => hGm.eval_matrix)
  have hg (j : Fin d) : Measurable (fun a => gramSchmidt ℝ (f a) j) := by
    refine wellFounded_lt.induction (C := fun j : Fin d => Measurable (fun a =>
      gramSchmidt ℝ (f a) j)) j ?_
    intro j ih
    have he (a : α) := gramSchmidt_def'' ℝ (f a) j
    have hsum : Measurable
        (fun a => ∑ i ∈ Finset.Iio j, (inner ℝ (gramSchmidt ℝ (f a) i) (f a j) /
          ‖gramSchmidt ℝ (f a) i‖ ^ 2) • gramSchmidt ℝ (f a) i) := by
      refine Finset.measurable_fun_sum _ fun i hi => ?_
      have h := ih i (Finset.mem_Iio.mp hi)
      exact ((h.inner (hf j)).div (h.norm.pow_const 2)).smul h
    have heq : (fun a => gramSchmidt ℝ (f a) j) = (fun a => f a j -
        ∑ i ∈ Finset.Iio j, (inner ℝ (gramSchmidt ℝ (f a) i) (f a j) /
          ‖gramSchmidt ℝ (f a) i‖ ^ 2) • gramSchmidt ℝ (f a) i) := by
      funext a
      exact eq_sub_of_add_eq (he a).symm
    rw [heq]
    exact (hf j).sub hsum
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  change Measurable (fun a => (gramSchmidtNormed ℝ (f a) j).ofLp i)
  apply (PiLp.continuous_apply 2 _ i).measurable.comp
  exact ((hg j).norm.inv).smul (hg j)

private theorem qrLog_eq_zero_of_mem_orthogonalGroup {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ orthogonalGroup (Fin d) ℝ) (hdet : Q.det ≠ 0) :
    qrLog Q hdet = 0 := by
  let f (j : Fin d) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Q.col j)
  have hGram := (mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ
  have hf : Orthonormal ℝ f := orthonormal_iff_ite.mpr fun i j => by
    simpa [f, PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply, Matrix.one_apply, mul_comm]
      using congrFun (congrFun hGram i) j
  funext i
  change Real.log ‖gramSchmidt ℝ f i‖ = 0
  rw [gramSchmidt_of_orthogonal ℝ hf.2, hf.1 i, Real.log_one]

/-- Rotating all columns by the same orthogonal map preserves the QR logs. -/
theorem qrLog_orthogonal_mul {Q G : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ orthogonalGroup (Fin d) ℝ) (hG : G.det ≠ 0)
    (hQG : (Q * G).det ≠ 0) : qrLog (Q * G) hQG = qrLog G hG := by
  have h := qrLog_mul Q G (UnitaryGroup.det_isUnit ⟨Q, hQ⟩).ne_zero hG
  rw [qrLog_eq_zero_of_mem_orthogonalGroup
    ((orthogonalGroup (Fin d) ℝ).mul_mem hQ (qrFrame_mem_orthogonalGroup G hG)), zero_add] at h
  exact h

end MatrixChaos
