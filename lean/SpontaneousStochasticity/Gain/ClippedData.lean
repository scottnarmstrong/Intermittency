module

public import SpontaneousStochasticity.Interfaces.Gain
public import SpontaneousStochasticity.Gain.StationaryEquation
import SpontaneousStochasticity.Shell.Restrictions
import Mathlib.Tactic.Positivity

/-! # Clipped comparison coefficients on the shell-law carrier -/

public section

namespace SpontaneousStochasticity.Gain

open Homogenization Homogenization.Book.Ch02 MeasureTheory Interfaces

/-- The three properties of the clipped coefficient needed to construct the
potential-space operator. Hypothesis: the statement of `p.comparison.field` (properties). -/
theorem comparison_clipped_operator_data_cond
    (h_properties : Compare.comparisonFieldPropertiesStmt)
    {d : ℕ} {gamma cstar c1 : ℝ} (P : ProbabilityMeasure (ShellSequence d))
    (hP : ShellLaw d gamma cstar P) (ν : {v : ℝ // 0 < v}) (m h0 : ℤ)
    (hblock : Compare.IsComparisonBlock gamma c1 h0) (hd : 2 ≤ d) {ψ : ℝ → ℝ}
    (hψ : Compare.IsComparisonBump ψ) :
    let h := Blocks.blockWidth c1 gamma
    let Btr := Compare.clippedComparisonSkew hd ψ (Blocks.normalizedUpperBlock P hP ν m h h0)
    let ρ := Compare.comparisonRadius hd
    StronglyMeasurable (Grad.shellSkewOperator Btr) ∧
      (∀ ω x, (Btr ω x).transpose = -Btr ω x) ∧
      (∀ ω, ‖Grad.shellSkewOperator Btr ω‖ ≤ ρ) ∧ 0 ≤ ρ ∧ ρ ≤ 1 / 10 := by
  let h := Blocks.blockWidth c1 gamma
  let Btr := Compare.clippedComparisonSkew hd ψ (Blocks.normalizedUpperBlock P hP ν m h h0)
  let ρ := Compare.comparisonRadius hd
  obtain ⟨_, hmat, _, _, hmeas, _⟩ :=
    h_properties d gamma cstar c1 P hP ν m h0 hblock ψ hψ
  have hm : @Measurable _ _ (Compare.comparisonUpperSigma d m h h0) MeasurableSpace.pi Btr := hmeas
  have hm' : @Measurable _ _ MeasurableSpace.pi MeasurableSpace.pi Btr :=
    hm.mono (Shell.restrictionSigma_le_ambient _ _) le_rfl
  refine ⟨Grad.stronglyMeasurable_shellSkewOperator_of_measurable_at_origin
    (m := ⟨MeasurableSpace.pi, le_rfl⟩) ((measurable_pi_apply (0 : Vec d)).comp hm'), ?_, ?_, ?_, ?_⟩
  · exact fun ω x => (hmat ω x).1
  · exact comparison_matrix_operator_bound fun ω x => (hmat ω x).2
  · dsimp only [ρ, Compare.comparisonRadius]
    positivity
  · exact min_le_left _ _

end SpontaneousStochasticity.Gain
