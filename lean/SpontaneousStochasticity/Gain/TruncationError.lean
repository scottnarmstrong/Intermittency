module

public import SpontaneousStochasticity.Gain.StationaryEquation
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The norm of the change in projected forcing under clipping -/

public section

namespace SpontaneousStochasticity.Gain

open Homogenization Homogenization.Book.Ch02 MeasureTheory Filter
open scoped ENNReal

variable {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
  {B Btr : ShellSequence d → Vec d → Mat d} {ρ : ℝ}

/-- Projection does not increase the difference of the norms, and the
coefficient difference is controlled by its pointwise Frobenius norm. -/
theorem comparison_truncation_error
    (hBtr : StronglyMeasurable (Grad.shellSkewOperator Btr)) (hρ : 0 ≤ ρ)
    (hbound : ∀ ω, ‖Grad.shellSkewOperator Btr ω‖ ≤ ρ)
    (e : Vec d) (he : ‖HilbertVec.ofVec e‖ = 1)
    (hf : MemLp (fun ω => HilbertVec.ofVec (matVecMul (B ω 0) e)) 2 P.toMeasure)
    {C : ℝ} (hC : 0 ≤ C)
    (hclip : eLpNorm (fun ω => matrixFrobeniusNorm (Btr ω 0 - B ω 0)) 2 P.toMeasure ≤ ENNReal.ofReal C) :
    let M := comparisonMultiplication (P := P) hBtr hρ hbound
    let R := (comparisonPot P).orthogonalProjectionOnto
    let b := comparisonForcing M e
    let b₀ := R (hf.toLp (fun ω => HilbertVec.ofVec (matVecMul (B ω 0) e)))
    |‖b‖ - ‖b₀‖| ≤ C := by
  let M := comparisonMultiplication (P := P) hBtr hρ hbound
  let z := comparisonLoading P e
  let y := hf.toLp _
  let R := (comparisonPot P).orthogonalProjectionOnto
  have ha : ∀ᵐ ω ∂P.toMeasure, ‖(M z - y : ComparisonL2 P) ω‖ ≤
      ‖matrixFrobeniusNorm (Btr ω 0 - B ω 0)‖ := by
    filter_upwards [Lp.coeFn_sub (M z) y, comparisonBoundedMultiplier_ae hBtr hρ hbound z,
      Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := HilbertVec.ofVec e),
      MemLp.coeFn_toLp hf] with ω h₁ h₂ h₃ h₄
    have hh : (M z - y : ComparisonL2 P) ω =
        matToHilbertOperator d (Btr ω 0 - B ω 0) (HilbertVec.ofVec e) := by
      rw [h₁]
      simp only [Pi.sub_apply, show M z ω = _ from h₂, show z ω = _ from h₃,
        Function.const_apply, show y ω = _ from h₄, Grad.shellSkewOperator, map_sub,
        sub_apply, matToHilbertOperator_apply, HilbertVec.applyMat_apply,
        HilbertVec.toVec_ofVec]
    rw [hh, Real.norm_eq_abs, abs_of_nonneg (matrixFrobeniusNorm_nonneg _)]
    refine ((matToHilbertOperator d _).le_opNorm _).trans ?_
    rw [he, mul_one]
    exact matrixOperatorNorm_le_matrixFrobeniusNorm _
  have hn : ‖M z - y‖ ≤ C := by
    rw [Lp.norm_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((eLpNorm_mono_ae (Lp.memLp (M z - y)).aestronglyMeasurable ha).trans hclip)).trans_eq
      (ENNReal.toReal_ofReal hC)
  change |‖R (M z)‖ - ‖R y‖| ≤ C
  calc
    _ ≤ ‖R (M z) - R y‖ := abs_norm_sub_norm_le _ _
    _ = ‖R (M z - y)‖ := by rw [map_sub]
    _ ≤ ‖M z - y‖ := (comparisonPot P).norm_orthogonalProjectionOnto_apply_le _
    _ ≤ C := hn

end SpontaneousStochasticity.Gain
