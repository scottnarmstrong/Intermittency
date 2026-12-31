module

public import AnomalousScaling.Model.Core.Structure
import AnomalousScaling.Prelim.Pullback.Cells
import AnomalousScaling.Prelim.Pullback.Measurable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Measurability of the structure functions

The measurability claim of AZ §5.1, applied to the observables of §1.2 and §1.4. The orthogonal
pullback writes the integrand of `(1.4)` through the cell matrices of `□_m` in the environment
`ω^{R,0}`, which are jointly measurable in `(R, ω)`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ}

private theorem measurable_cellAverage_of_matrices {ι : Type*} [Fintype ι] (e e' : Vec d) {p : ℝ}
    (hp : 0 ≤ p) (N : ℝ) (Q : ι → (ℤ → ShellField d) × Matrix.orthogonalGroup (Fin d) ℝ → Mat d)
    (hQ : ∀ y i j, Measurable fun t ↦ Q y t i j) :
    Measurable fun t : (ℤ → ShellField d) × Matrix.orthogonalGroup (Fin d) ℝ ↦
      (∑ y, |vecDot (matVecMul (matTranspose (Q y t)) e')
        (matVecMul (matTranspose t.2.1) e)| ^ p) / N := by
  refine (Finset.measurable_sum _ fun y _ ↦ ?_).div_const _
  have hR : ∀ i j, Measurable fun t : (ℤ → ShellField d) × Matrix.orthogonalGroup (Fin d) ℝ ↦
      t.2.1 i j := fun i j ↦
    ((continuous_subtype_val.matrix_elem i j).measurable).comp measurable_snd
  have h : Measurable fun t ↦ vecDot (matVecMul (matTranspose (Q y t)) e')
      (matVecMul (matTranspose t.2.1) e) :=
    Finset.measurable_sum _ fun i _ ↦
      (Finset.measurable_sum _ fun j _ ↦ (hQ y j i).mul_const _).mul
        (Finset.measurable_sum _ fun j _ ↦ (hR j i).mul_const _)
  exact (Real.continuous_rpow_const hp).measurable.comp (continuous_abs.measurable.comp h)

/-- The cell moment is jointly measurable in the environment and rotation, on the
scale range of AZ (1.4). -/
theorem measurable_cellMoment (M : ABKModel d) (n m : ℤ) (e e' : Vec d) {p : ℝ}
    (hnm : n ≤ m - 2) (hp : 2 ≤ p) :
    Measurable (fun t : (ℤ → ShellField d) × Matrix.orthogonalGroup (Fin d) ℝ ↦
      cellMoment M n e e' p m t.2 t.1) := by
  have : NeZero d := ⟨by have := M.shellPrefix.dimension; omega⟩
  have hl : n + 2 ≤ m := by lia
  have : Fintype (cellIndex d n (m - 2)) := (finite_cellIndex d n (m - 2)).fintype
  have hQ : ∀ (y : cellIndex d n (m - 2)) (i j : Fin d),
      Measurable fun t : (ℤ → ShellField d) × Matrix.orthogonalGroup (Fin d) ℝ ↦
        cellMatrix M.nu_pos hl (z := 0) (z' := y.1) (by simp) (envPull t.2.1 0 t.1) i j := by
    intro y i j
    have hy : y.1 - 0 ∈ cellIndex d n (m - 2) := by simp
    have h := (measurable_cellMatrix_envPull M.nu_pos hl hy i j).comp
      (measurable_swap (α := ℤ → ShellField d) (β := Matrix.orthogonalGroup (Fin d) ℝ))
    exact h
  have h := measurable_cellAverage_of_matrices e e' (by linarith only [hp] : 0 ≤ p)
    (Nat.card (cellIndex d n (m - 2))) _ hQ
  have heq := funext fun t : (ℤ → ShellField d) × Matrix.orthogonalGroup (Fin d) ℝ ↦
    cellMoment_eq_cellMatrix M hl e e' p t.2 t.1
  rw [heq]
  exact h

/-- The normalized fixed-rotation moment is jointly measurable. -/
theorem measurable_rotStructure (M : ABKModel d) (n m : ℤ) (e e' : Vec d) {p : ℝ}
    (hnm : n ≤ m - 2) (hp : 2 ≤ p) :
    Measurable (fun t : (ℤ → ShellField d) × Matrix.orthogonalGroup (Fin d) ℝ ↦
      rotStructure M n e e' p m t.2 t.1) :=
  measurable_const.mul (measurable_cellMoment M n m e e' hnm hp)

/-- The Haar-integrated sample structure function is measurable in the environment. -/
theorem measurable_sampleStructure (M : ABKModel d) (n m : ℤ) (e e' : Vec d) {p : ℝ}
    (hnm : n ≤ m - 2) (hp : 2 ≤ p) :
    Measurable (sampleStructure M n e e' p m) := by
  have : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have := isProbabilityMeasure_haarO (d := d)
  exact (measurable_rotStructure M n m e e' hnm hp).ennreal_ofReal.lintegral_prod_right'

end AnomalousScaling
