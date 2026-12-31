module

public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import AnomalousScaling.Block.Defect3.EnergyMoment
import AnomalousScaling.Proof.Recurrence.Matrix
import AnomalousScaling.Proof.Recurrence.BlockMeasurable
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Two-scale increment residuals

AZ, Section 14, lines 199–203. Subtract the block factorization for the reference cell matrices and
use Hölder for the child error multiplied by the fresh matrix.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling

open Proof TwoLevel Block

/-- The Euclidean norm of a measurable vector is measurable. -/
private theorem inc_aestronglyMeasurable_vecNorm {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → Vec d} (hX : AEMeasurable X μ) :
    AEStronglyMeasurable (fun ω ↦ vecNorm (X ω)) μ :=
  ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).norm.measurable.comp_aemeasurable hX).aestronglyMeasurable

/-- Directional cell readouts preserve measurability. -/
theorem inc_aemeasurable_cell_readout {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Q : Ω → Mat d} (hQ : AEMeasurable Q μ) (e' : Vec d) :
    AEMeasurable (fun ω ↦ matVecMul (matTranspose (Q ω)) e') μ :=
  recurrence_aemeasurable_transposeMul hQ aemeasurable_const

/-- Transfer the three errors of the matrix factorization to the increment
residual in the same vector norm. -/
theorem inc_first_residual {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H H₀ : Ω → Vec d} {Q Q₀ T : Ω → Mat d}
    (hH : AEMeasurable H μ) (hH₀ : AEMeasurable H₀ μ)
    (hT : AEMeasurable T μ)
    {e' : Vec d} (he' : vecNorm e' = 1) {q a b c r : ℝ} (hq : 1 ≤ q)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hc : 0 ≤ c) (hr0 : 0 ≤ r)
    (h₁ : eLpNorm (fun ω ↦ vecNorm (H ω - matVecMul (matTranspose (Q ω)) e'))
      (ENNReal.ofReal q) μ ≤ ENNReal.ofReal a)
    (h₂ : eLpNorm (fun ω ↦ matrixOperatorNorm (Q ω - Q₀ ω * (1 + T ω)))
      (ENNReal.ofReal q) μ ≤ ENNReal.ofReal b)
    (h₃ : eLpNorm (fun ω ↦ vecNorm (H₀ ω - matVecMul (matTranspose (Q₀ ω)) e'))
      (ENNReal.ofReal (2 * q)) μ ≤ ENNReal.ofReal c)
    (h₄ : eLpNorm (fun ω ↦ matrixOperatorNorm (1 + T ω))
      (ENNReal.ofReal (2 * q)) μ ≤ ENNReal.ofReal r) :
    eLpNorm (fun ω ↦ vecNorm (H ω - matVecMul (matTranspose (1 + T ω)) (H₀ ω)))
      (ENNReal.ofReal q) μ ≤ ENNReal.ofReal ((a + b) + c * r) := by
  let A := fun ω ↦ vecNorm (H ω - matVecMul (matTranspose (Q ω)) e')
  let B := fun ω ↦ matrixOperatorNorm (Q ω - Q₀ ω * (1 + T ω))
  let C := fun ω ↦ vecNorm (H₀ ω - matVecMul (matTranspose (Q₀ ω)) e')
  let R := fun ω ↦ matrixOperatorNorm (1 + T ω)
  let F := fun ω ↦ vecNorm (H ω - matVecMul (matTranspose (1 + T ω)) (H₀ ω))
  have h1T : AEMeasurable (fun ω ↦ 1 + T ω) μ :=
    AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦
      ((Matrix.measurable_apply (i := i) (j := j)).comp_aemeasurable hT).const_add _
  have hFm : AEStronglyMeasurable F μ :=
    inc_aestronglyMeasurable_vecNorm (hH.sub (recurrence_aemeasurable_transposeMul h1T hH₀))
  have hpoint (ω) : ‖F ω‖ ≤ ((A + B) + C * R) ω := by
    let V := matTranspose (1 + T ω)
    let L := Q ω - Q₀ ω * (1 + T ω)
    let h := H₀ ω - matVecMul (matTranspose (Q₀ ω)) e'
    let k := H ω - matVecMul (matTranspose (Q ω)) e'
    have hsplit : H ω - matVecMul V (H₀ ω) =
        (k + matVecMul (matTranspose L) e') + -(matVecMul V h) := by
      change H ω - V.mulVec (H₀ ω) = (k + L.transpose.mulVec e') + -(V.mulVec h)
      have hr : L.transpose.mulVec e' =
          (Q ω).transpose.mulVec e' - V.mulVec ((Q₀ ω).transpose.mulVec e') := by
        dsimp only [L, V]
        rw [Matrix.transpose_sub, Matrix.sub_mulVec, Matrix.transpose_mul, Matrix.mulVec_mulVec]
        rfl
      rw [hr]
      change _ = _ + -(V.mulVec (H₀ ω - (Q₀ ω).transpose.mulVec e'))
      rw [Matrix.mulVec_sub]
      change _ = H ω - (Q ω).transpose.mulVec e' + _ + _
      abel
    have hL : vecNorm (matVecMul (matTranspose L) e') ≤ B ω := by
      simpa only [matrixOperatorNorm_matTranspose, he', mul_one] using
        vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (matTranspose L) e'
    have hV : vecNorm (-(matVecMul V h)) ≤ C ω * R ω := by
      have hn (w : Vec d) : vecNorm (-w) = vecNorm w := by
        change ‖WithLp.toLp 2 (-w)‖ = ‖WithLp.toLp 2 w‖
        exact norm_neg _
      rw [hn, mul_comm]
      simpa only [V, matrixOperatorNorm_matTranspose] using
        vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm V h
    change ‖vecNorm (H ω - matVecMul V (H₀ ω))‖ ≤ _
    rw [Real.norm_of_nonneg (vecNorm_nonneg _), hsplit]
    exact (chain_vecNorm_add_le _ _).trans (add_le_add
      ((chain_vecNorm_add_le _ _).trans (add_le_add_right hL _)) hV)
  have hCR : eLpNorm (C * R) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (c * r) :=
    blk_eLpNorm_mul_le (zero_lt_one.trans_le hq) h₃ h₄ hc
  refine (eLpNorm_mono_real (p := ENNReal.ofReal q) hFm hpoint).trans
    ((eLpNorm_add_le (ENNReal.one_le_ofReal.2 hq)).trans ?_)
  refine (add_le_add ((eLpNorm_add_le (ENNReal.one_le_ofReal.2 hq)).trans
    (add_le_add h₁ h₂)) hCR).trans_eq ?_
  rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (add_nonneg ha hb) (mul_nonneg hc hr0)]

end AnomalousScaling
