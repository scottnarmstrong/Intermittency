module

public import SpontaneousStochasticity.Compare.Translation
public import SpontaneousStochasticity.Compare.Corrector

/-! # The translated equation and its difference quotient -/

public section

namespace SpontaneousStochasticity.Compare

open Grad Homogenization MeasureTheory Filter
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem comparisonPullback_const (hP : ShellLaw d gamma cstar P)
    (y : Vec d) (v : HilbertVec d) :
    comparisonPullback hP y (Lp.const 2 P.toMeasure v) = Lp.const 2 P.toMeasure v := by
  apply Lp.ext
  have he := Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := v)
  filter_upwards [ae_comparisonPullback hP y (Lp.const 2 P.toMeasure v), he,
    (Shell.measurePreserving_translate hP y).quasiMeasurePreserving.ae_eq_comp he] with j h₁ h₂ h₃
  exact h₁.trans (h₃.trans h₂.symm)

private theorem comparisonPullback_coefficient (hP : ShellLaw d gamma cstar P) (y : Vec d)
    (K : Lp (HilbertVec d →L[ℝ] HilbertVec d) ∞ P.toMeasure) (f : ShellGradientL2 P) :
    comparisonPullback hP y (shellBoundedCoefficientOperator K f) =
      shellBoundedCoefficientOperator (comparisonPullback hP y K) (comparisonPullback hP y f) := by
  apply Lp.ext
  filter_upwards [ae_comparisonPullback hP y (shellBoundedCoefficientOperator K f),
    ae_shellBoundedCoefficientOperator_apply (comparisonPullback hP y K) (comparisonPullback hP y f),
    ae_comparisonPullback hP y K, ae_comparisonPullback hP y f,
    (Shell.measurePreserving_translate hP y).quasiMeasurePreserving.ae_eq_comp
      (ae_shellBoundedCoefficientOperator_apply K f)] with j h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, h₄, h₅]
  rfl

private theorem comparison_coefficient_sub_left
    (A B : Lp (HilbertVec d →L[ℝ] HilbertVec d) ∞ P.toMeasure) (f : ShellGradientL2 P) :
    shellBoundedCoefficientOperator (A - B) f =
      shellBoundedCoefficientOperator A f - shellBoundedCoefficientOperator B f := by
  apply Lp.ext
  filter_upwards [ae_shellBoundedCoefficientOperator_apply (A - B) f,
    ae_shellBoundedCoefficientOperator_apply A f, ae_shellBoundedCoefficientOperator_apply B f,
    Lp.coeFn_sub A B, Lp.coeFn_sub (shellBoundedCoefficientOperator A f)
      (shellBoundedCoefficientOperator B f)] with j h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₅, Pi.sub_apply, h₂, h₃, h₄, Pi.sub_apply, sub_apply]

private theorem comparison_coefficient_smul_left (r : ℝ)
    (A : Lp (HilbertVec d →L[ℝ] HilbertVec d) ∞ P.toMeasure) (f : ShellGradientL2 P) :
    shellBoundedCoefficientOperator (r • A) f = r • shellBoundedCoefficientOperator A f := by
  apply Lp.ext
  filter_upwards [ae_shellBoundedCoefficientOperator_apply (r • A) f,
    ae_shellBoundedCoefficientOperator_apply A f, Lp.coeFn_smul r A,
    Lp.coeFn_smul r (shellBoundedCoefficientOperator A f)] with j h₁ h₂ h₃ h₄
  rw [h₁, h₄, Pi.smul_apply, h₂, h₃, Pi.smul_apply, smul_apply]

/-- Difference quotient of a stationary sample field along a shift. -/
@[expose] noncomputable def comparisonDifferenceQuotient {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hP : ShellLaw d gamma cstar P) (y : Vec d) (δ : ℝ) (f : Lp E p P.toMeasure) :
    Lp E p P.toMeasure :=
  δ⁻¹ • (comparisonPullback hP y f - f)

/-- The difference quotient of a comparison corrector solves the same
operator equation, with the translated gradient and the coefficient
difference quotient as the new load. -/
theorem comparison_corrector_difference_equation (hP : ShellLaw d gamma cstar P)
    (K : Lp (HilbertVec d →L[ℝ] HilbertVec d) ∞ P.toMeasure)
    (sign : ℝ) (e : Vec d) (F : ShellGradientL2 P)
    (hF : IsComparisonSolution K sign (comparisonCorrectorLoad K sign e) F)
    (y : Vec d) (δ : ℝ) :
    let G := Lp.const 2 P.toMeasure (HilbertVec.ofVec e) + F
    IsComparisonSolution K sign
      (sign • shellBoundedCoefficientOperator (comparisonDifferenceQuotient hP y δ K)
        (comparisonPullback hP y G))
      (comparisonDifferenceQuotient hP y δ F) := by
  intro G
  let Q := comparisonProjection P
  let M := shellBoundedCoefficientOperator K
  let U := comparisonPullback hP y (E := HilbertVec d) (p := 2)
  let e₀ : ShellGradientL2 P := Lp.const 2 P.toMeasure (HilbertVec.ofVec e)
  let N := shellBoundedCoefficientOperator (comparisonPullback hP y K)
  have heq : F + sign • Q (M G) = 0 := by
    have hh := (isComparisonSolution_iff_projected K sign (comparisonCorrectorLoad K sign e) F).mp hF
    change F + sign • Q (M F) = -Q (sign • M e₀) at hh
    change F + sign • Q (M (e₀ + F)) = 0
    rw [map_add, map_add, smul_add, ← add_assoc, add_right_comm, hh, map_smul, neg_add_cancel]
  have hUeq : U F + sign • Q (N (U G)) = 0 := by
    have h := congrArg U heq
    rw [map_add, map_smul, map_zero] at h
    change U F + sign • comparisonPullback hP y (comparisonProjection P (M G)) = 0 at h
    rwa [← comparisonProjection_pullback, comparisonPullback_coefficient] at h
  have hUG : U G - G = U F - F := by
    change U (e₀ + F) - (e₀ + F) = _
    rw [map_add, show U e₀ = e₀ from comparisonPullback_const hP y _]
    abel
  let D := shellBoundedCoefficientOperator (comparisonPullback hP y K - K)
  have hsplit : N (U G) - M G = M (U F - F) + D (U G) := by
    rw [← hUG, map_sub]
    change N (U G) - M G = M (U G) - M G +
      shellBoundedCoefficientOperator (comparisonPullback hP y K - K) (U G)
    rw [comparison_coefficient_sub_left]
    change N (U G) - M G = M (U G) - M G + (N (U G) - M (U G))
    abel
  have hsub : (U F - F) + sign • Q (M (U F - F)) = -Q (sign • D (U G)) := by
    have h := sub_eq_zero.mpr (hUeq.trans heq.symm)
    rw [add_sub_add_comm, ← smul_sub, ← map_sub, hsplit, map_add, smul_add,
      ← add_assoc] at h
    rw [map_smul]
    exact eq_neg_of_add_eq_zero_left h
  apply (isComparisonSolution_iff_projected _ _ _ _).mpr
  unfold comparisonDifferenceQuotient
  change δ⁻¹ • (U F - F) + sign • Q (M (δ⁻¹ • (U F - F))) =
    -Q (sign • shellBoundedCoefficientOperator (δ⁻¹ • (comparisonPullback hP y K - K)) (U G))
  rw [comparison_coefficient_smul_left, map_smul, map_smul,
    smul_comm sign δ⁻¹, ← smul_add, hsub, smul_neg,
    smul_comm sign δ⁻¹, map_smul, map_smul, map_smul]
end SpontaneousStochasticity.Compare
