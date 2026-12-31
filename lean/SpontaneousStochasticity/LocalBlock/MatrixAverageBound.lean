module

public import SpontaneousStochasticity.LocalBlock.PhysicalMatrixAverage
public import SpontaneousStochasticity.LocalBlock.AverageBound
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import SpontaneousStochasticity.Shell.Actions

/-! # The matrix contribution across all interior parents -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Interfaces.Dirmean
open scoped ENNReal Matrix.Norms.L2Operator

/-- Each complete parent matrix average has the fourth norm of the
reference average. Averaging the operator norms and restricting to
the upper event preserve the reference bound. -/
theorem localBlock_matrixAverageBound {d : ℕ} [NeZero d] {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (J : ShellSequence d → Mat d) (hJ : Measurable J)
    (S : Finset (Fin d → ℤ)) (Z₀ : Finset (Vec d))
    (z : (Fin d → ℤ) → Vec d) (Z : (Fin d → ℤ) → Finset (Vec d))
    (hZ : ∀ a ∈ S, Z a = Z₀.image (· + z a))
    (E : Set (ShellSequence d)) (hE : MeasurableSet E)
    (c x y : ℝ) (hc : 0 ≤ c) (ρ : ℝ≥0∞)
    (hRef : eLpNorm (fun ω => matrixOperatorNorm (localBlock_physicalMatrixAverage Z₀ J ω))
      4 P.toMeasure ≤ ENNReal.ofReal x + ENNReal.ofReal y * ρ) :
    eLpNorm (E.indicator (fun ω => c * ((S.card : ℝ)⁻¹ *
      ∑ a ∈ S, matrixOperatorNorm (localBlock_physicalMatrixAverage (Z a) J ω)))) 4 P.toMeasure ≤
    ENNReal.ofReal (c * x) + ENNReal.ofReal (c * y) * ρ := by
  let L := ENNReal.ofReal x + ENNReal.ofReal y * ρ
  have hm : Measurable (localBlock_physicalMatrixAverage Z₀ J) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    simp only [localBlock_physicalMatrixAverage, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    exact measurable_const.mul (Finset.measurable_fun_sum Z₀ (fun y _ =>
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hJ)).comp
        (Shell.measurePreserving_translate hP y).measurable))
  have haes : AEStronglyMeasurable
      (fun ω => matrixOperatorNorm (localBlock_physicalMatrixAverage Z₀ J ω)) P.toMeasure := by
    have hnorm : Measurable (fun ω => ‖localBlock_physicalMatrixAverage Z₀ J ω‖) := hm.norm
    simpa only [matrixOperatorNorm_eq_l2_opNorm] using hnorm.aestronglyMeasurable
  have hEach (a : Fin d → ℤ) (ha : a ∈ S) :
      eLpNorm (fun ω => matrixOperatorNorm (localBlock_physicalMatrixAverage (Z a) J ω))
        4 P.toMeasure ≤ L := by
    rw [hZ a ha, localBlock_physicalMatrixAverage_translate]
    exact (eLpNorm_comp_measurePreserving haes (Shell.measurePreserving_translate hP (z a))).trans_le hRef
  have hh := localBlock_averageBound_le P.toMeasure S _ L hEach
  refine (localBlock_indicator_scaled_le P.toMeasure E hE _ c hc L hh).trans_eq ?_
  dsimp only [L]
  rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul hc]

end SpontaneousStochasticity.LocalBlock
