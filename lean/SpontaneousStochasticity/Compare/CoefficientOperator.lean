module

public import SpontaneousStochasticity.Compare.Equation
import SpontaneousStochasticity.Compare.Radius

/-! # The bounded multiplier of the comparison field -/

public section

namespace SpontaneousStochasticity.Compare

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Grad Homogenization Homogenization.Book.Ch02 MeasureTheory Filter
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem clipped_operator_pointwise_bound (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hd : 2 ≤ d) {psi : ℝ → ℝ}
    (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1) (hzero : ∀ t ≥ 1, psi t = 0)
    (j : ShellSequence d) :
    ‖shellSkewOperator (clippedUpperBlock P hP nu m h h0 hd psi) j‖ ≤ comparisonRadius hd := by
  rw [norm_shellSkewOperator_eq_matrixOperatorNorm]
  exact (matrixOperatorNorm_le_matrixFrobeniusNorm _).trans
    (comparisonClip_frobenius_le (comparisonRadius_pos_of_dimension hd) hpsi hzero _)

private theorem clipped_operator_memLp_top (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hd : 2 ≤ d) {psi : ℝ → ℝ}
    (hcont : Continuous psi) (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ 1, psi t = 0) :
    MemLp (shellSkewOperator (clippedUpperBlock P hP nu m h h0 hd psi)) ∞ P.toMeasure := by
  have hm := clippedUpperBlock_measurable_upper hP nu m h h0 hd hcont 0
  have hm' := hm.mono (shellIndexSigma_le_borel _) le_rfl
  have hs := stronglyMeasurable_shellSkewOperator_of_measurable_at_origin
    (m := ⟨MeasurableSpace.pi, le_rfl⟩) hm'
  exact memLp_top_of_bound hs.aestronglyMeasurable (comparisonRadius hd)
    (Eventually.of_forall (clipped_operator_pointwise_bound hP nu m h h0 hd hpsi hzero))

/-- Multiplication data for B_tr on the stationary probability space. -/
noncomputable def clippedUpperBlockOperator (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hd : 2 ≤ d) {psi : ℝ → ℝ}
    (hcont : Continuous psi) (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ 1, psi t = 0) :
    Lp (HilbertVec d →L[ℝ] HilbertVec d) ∞ P.toMeasure :=
  (clipped_operator_memLp_top hP nu m h h0 hd hcont hpsi hzero).toLp _

/-- The multiplier acts by the clipped field evaluated at the origin. -/
theorem ae_clippedUpperBlockOperator (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hd : 2 ≤ d) {psi : ℝ → ℝ}
    (hcont : Continuous psi) (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ 1, psi t = 0) :
    (⇑(clippedUpperBlockOperator hP nu m h h0 hd hcont hpsi hzero) :
      ShellSequence d → HilbertVec d →L[ℝ] HilbertVec d) =ᵐ[P.toMeasure]
      shellSkewOperator (clippedUpperBlock P hP nu m h h0 hd psi) :=
  (clipped_operator_memLp_top hP nu m h h0 hd hcont hpsi hzero).coeFn_toLp

theorem norm_clippedUpperBlockOperator_le (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hd : 2 ≤ d) {psi : ℝ → ℝ}
    (hcont : Continuous psi) (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ 1, psi t = 0) :
    ‖clippedUpperBlockOperator hP nu m h h0 hd hcont hpsi hzero‖ ≤ comparisonRadius hd := by
  have hb : ∀ᵐ j ∂P.toMeasure, ‖clippedUpperBlockOperator hP nu m h h0 hd hcont hpsi hzero j‖ ≤
      comparisonRadius hd := by
    filter_upwards [ae_clippedUpperBlockOperator hP nu m h h0 hd hcont hpsi hzero] with j hj
    rw [hj]
    exact clipped_operator_pointwise_bound hP nu m h h0 hd hpsi hzero j
  simpa only [ENNReal.toReal_top, inv_zero, Real.rpow_zero, one_mul] using
    Lp.norm_le_of_ae_bound (comparisonRadius_pos_of_dimension hd).le hb

/-- At exponent two the actual comparison field admits the signed inverse
on the common closed potential space. -/
theorem existsUnique_clippedUpperBlock_solution_two (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hd : 2 ≤ d) {psi : ℝ → ℝ}
    (hcont : Continuous psi) (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ 1, psi t = 0) (sign : ℝ) (hs : |sign| = 1) (H : ShellGradientL2 P) :
    let K := clippedUpperBlockOperator hP nu m h h0 hd hcont hpsi hzero
    ∃ V : ShellGradientL2 P, IsComparisonSolution K sign H V ∧
      ‖V‖ ≤ (4 / 3) * ‖comparisonProjection P H‖ ∧
      ∀ V' : ShellGradientL2 P, IsComparisonSolution K sign H V' → V' = V :=
  existsUnique_comparison_solution_two _
    ((norm_clippedUpperBlockOperator_le hP nu m h h0 hd hcont hpsi hzero).trans
      ((comparisonRadius_le_tenth hd).trans (by norm_num))) sign hs H

end SpontaneousStochasticity.Compare
