module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.neZero_of_model
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Genealogy.Descent.Average
import AnomalousScaling.Frozen.Defs.sigmaLE
import AnomalousScaling.Prelim.Pullback.Independence
import AnomalousScaling.Frozen.cube_isDomain
import IntermittentField.Block.Objects.Measurable

/-! # Finite range of the cube matrices, and the remark at `06:34`

Cube matrices on cubes of scale `s` at distance `≥ √d 3^s` are independent (the range of dependence of the shells); and if a
random cell is independent of the shells with law at most `K` times uniform, expected cell averages are multiplied by at most `K`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- Finite range: the cube matrices of two sets in cubes of scale `s` which are `√d 3^s` apart are independent. -/
theorem gndesc_indepFun_cubeMatrix (M : ABKModel d) [NeZero d] {cstar γ : ℝ} (hM : IsShellModel M γ cstar)
    (s : ℤ) (x x' : Vec d) {Q Q' : Set (Vec d)} (hQ : MeasurableSet Q) (hQ' : MeasurableSet Q')
    (hQV : Q ⊆ cube x s) (hQV' : Q' ⊆ cube x' s)
    (hdist : ∀ y ∈ cube x s, ∀ y' ∈ cube x' s, Real.sqrt d * (3 : ℝ) ^ s ≤ Book.Ch02.vecNorm (y - y')) :
    ProbabilityTheory.IndepFun (cubeMatrix M.nu_pos s x Q) (cubeMatrix M.nu_pos s x' Q') M.P.toMeasure :=
  (ProbabilityTheory.IndepFun_iff_Indep _ _ _).2 <|
    ProbabilityTheory.indep_of_indep_of_le_right
      (ProbabilityTheory.indep_of_indep_of_le_left
        (indep_sigmaLE M hM.2.2 s (cube_isDomain _ _).1.measurableSet
          (cube_isDomain _ _).1.measurableSet hdist)
        (bkobj_measurable_cubeMatrix_sigmaLE M s x hQ hQV).comap_le)
      (bkobj_measurable_cubeMatrix_sigmaLE M s x' hQ' hQV').comap_le

/-- The remark at `06:34`: if the cell `Q` is independent of the shells with `P[Q = y] ≤ K / #S`, then the expectation
over `Q` of `F(Q, ·)` is at most `K` times the expected cell average. -/
theorem gndesc_lintegral_weighted {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Set (Fin d → ℤ)}
    (hS : S.Finite) (w : S → ℝ≥0∞) {K : ℝ≥0∞} (hw : ∀ y, w y ≤ K * (Nat.card S : ℝ≥0∞)⁻¹)
    (F : S → Ω → ℝ) (hF : ∀ y, AEMeasurable (F y) μ) (hF0 : ∀ y ω, 0 ≤ F y ω) :
    ∑ᶠ y : S, w y * ∫⁻ ω, ENNReal.ofReal (F y ω) ∂μ ≤
      K * ∫⁻ ω, ENNReal.ofReal (cellAvg S fun y ↦ F y ω) ∂μ := by
  have := hS.to_subtype
  have := Fintype.ofFinite S
  rw [gndesc_lintegral_cellAvg hS F hF hF0, ← mul_assoc]
  simp only [finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [mul_assoc]
  exact mul_le_mul' (hw y) le_rfl |>.trans_eq (mul_assoc _ _ _)

end IntermittentField
