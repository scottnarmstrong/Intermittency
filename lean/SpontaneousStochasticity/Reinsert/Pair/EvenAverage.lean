module

public import SpontaneousStochasticity.Grad.BoundedSolve
import SpontaneousStochasticity.Reinsert.Close.KernelAverage
import SpontaneousStochasticity.Reinsert.StationaryMollification

/-! # Kernel averages of the half-sum of two stationary fields -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Grad
open scoped ENNReal

/-- Kernel averaging respects the half-sum of square-integrable stationary
fields, up to equality on the shell law. -/
theorem reinsertion_average_half_add {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (η : Measure (Vec d)) [IsFiniteMeasure η] (F G : ShellGradientL2 P) :
    let A (F : ShellGradientL2 P) (ω : ShellSequence d) := ∫ x, shellRealization F ω x ∂η
    A ((1 / 2 : ℝ) • (F + G)) =ᵐ[P.toMeasure] (1 / 2 : ℝ) • (A F + A G) := by
  intro A
  have he : (⇑((1 / 2 : ℝ) • (F + G) : ShellGradientL2 P) : ShellSequence d → HilbertVec d)
      =ᵐ[P.toMeasure] (1 / 2 : ℝ) • ((⇑F : ShellSequence d → HilbertVec d) + ⇑G) := by
    refine (Lp.coeFn_smul (1 / 2 : ℝ) (F + G)).trans ?_
    exact (Lp.coeFn_add F G).fun_comp ((1 / 2 : ℝ) • ·)
  have hi (V : ShellGradientL2 P) : ∀ᵐ ω ∂P.toMeasure, Integrable (shellRealization V ω) η :=
    (ae_memLp_two_shellRealization hP (Lp.stronglyMeasurable V).measurable (Lp.memLp V) η).mono
      fun _ h => h.integrable (by norm_num)
  filter_upwards [reinsertion_kernel_average_congr hP η he, hi F, hi G] with ω hw hf hg
  change (∫ x, shellRealization ((1 / 2 : ℝ) • (F + G) : ShellGradientL2 P) ω x ∂η) = _
  rw [show (∫ x, shellRealization ((1 / 2 : ℝ) • (F + G) : ShellGradientL2 P) ω x ∂η) = _ from hw]
  change (∫ x, (1 / 2 : ℝ) • (shellRealization F ω x + shellRealization G ω x) ∂η) = _
  rw [integral_smul, integral_add hf hg]
  rfl

end SpontaneousStochasticity.Reinsert
