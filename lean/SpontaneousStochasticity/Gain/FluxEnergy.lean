module

public import SpontaneousStochasticity.Gain.ScalarFormula
import Mathlib.Tactic.FieldSimp

/-! # The energy identity for the stationary comparison flux -/

public section

namespace SpontaneousStochasticity.Gain

open Homogenization MeasureTheory Interfaces
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {B : ShellSequence d → Vec d → Mat d} {ρ : ℝ}

private theorem comparison_loaded_norm_sq (hP : ShellLaw d gamma cstar P)
    (e : Vec d) (he : ‖HilbertVec.ofVec e‖ = 1) (U : comparisonPot P) :
    (∫ ω, ‖HilbertVec.ofVec e + (U : ComparisonL2 P) ω‖ ^ 2 ∂P.toMeasure) =
      1 + ‖U‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq]
  rw [← comparison_loading_inner]
  let c := comparisonLoading P e
  change ⟪c + U.val, c + U.val⟫_ℝ = 1 + ⟪U, U⟫_ℝ
  rw [inner_add_left, inner_add_right, inner_add_right, comparison_const_inner hP,
    comparison_const_inner_self e he, add_zero, real_inner_comm c U.val,
    comparison_const_inner hP, zero_add]
  rfl

/-- The energy clause in sections/04-fixed-cutoff.tex:798. -/
theorem comparison_flux_energy (hP : ShellLaw d gamma cstar P)
    (hB : StronglyMeasurable (Grad.shellSkewOperator B)) (hρ : 0 ≤ ρ)
    (hbound : ∀ ω, ‖Grad.shellSkewOperator B ω‖ ≤ ρ)
    (hskew : ∀ ω x, (B ω x).transpose = -B ω x)
    {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) (e : Vec d) (he : ‖HilbertVec.ofVec e‖ = 1)
    (F : ComparisonL2 P)
    (hF : Grad.IsShellStationaryGradient P (fun ω => s • (1 : Mat d) + σ • B ω 0) e F) :
    Gain.clippedEffectiveDiffusivity P σ B e s F =
      s * ∫ ω, ‖HilbertVec.ofVec e + F ω‖ ^ (2 : ℕ) ∂P.toMeasure := by
  let M := comparisonMultiplication (P := P) hB hρ hbound
  let T := comparisonCompression M
  let b := comparisonForcing M e
  let U := comparisonResolvent T (s / σ) b
  have hT : star T = -T :=
    comparisonCompression_skew hB hρ hbound (comparison_matrix_skew hskew)
  have heq : F = ((-U : comparisonPot P) : ComparisonL2 P) :=
    (comparison_stationary_resolvent hP hB hρ hbound hskew hs hσ e F).mp hF
  have hf : Gain.clippedEffectiveDiffusivity P σ B e s F = s + σ * ⟪b, U⟫_ℝ :=
    comparison_scalar_formula hP hB hρ hbound hskew hs hσ e he F hF
  have hi : ⟪b, U⟫_ℝ = (s / σ) * ‖U‖ ^ 2 := by
    change ⟪b, comparisonResolvent T (s / σ) b⟫_ℝ = _
    rw [comparisonResolvent_inner T hT (div_pos hs hσ),
      ← comparisonResolvent_norm_sq T hT (div_pos hs hσ)]
  rw [hf, heq, comparison_loaded_norm_sq hP e he, norm_neg, hi, ← mul_assoc,
    mul_div_cancel₀ _ hσ.ne', mul_add, mul_one]

end SpontaneousStochasticity.Gain
