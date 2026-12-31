module

public import SpontaneousStochasticity.Shell.Restrictions
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Fourth moments on an exceptional upper-shell event -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory ProbabilityTheory Homogenization
open scoped ENNReal

/-- Independence separates the upper-shell multiplier and the lower-shell
score in the fourth moment at sections/05-contraction.tex:466.
Hölder's inequality bounds the remaining upper-shell integral by the
sixteenth moment of the multiplier and the exceptional probability. -/
theorem localBlock_highEvent_fourth {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (M Y : ShellSequence d → ℝ≥0∞) (E : Set (ShellSequence d))
    (hM : @Measurable _ _ (Shell.upperSigma m) _ M)
    (hY : @Measurable _ _ (Shell.lowerSigma m (Set.univ : Set (Vec d))) _ Y)
    (hE : @MeasurableSet _ (Shell.upperSigma m) E) :
    (∫⁻ ω, E.indicator (fun x => M x ^ (2 : ℕ) * Y x) ω ^ (4 : ℕ) ∂P.toMeasure) ^
        (1 / 4 : ℝ) ≤
      ((∫⁻ ω, M ω ^ (16 : ℕ) ∂P.toMeasure) ^ (1 / 8 : ℝ)) *
        (P.toMeasure E) ^ (1 / 8 : ℝ) *
        (∫⁻ ω, Y ω ^ (4 : ℕ) ∂P.toMeasure) ^ (1 / 4 : ℝ) := by
  let ambient : MeasurableSpace (ShellSequence d) := inferInstance
  let L := Shell.lowerSigma m (Set.univ : Set (Vec d))
  let U : MeasurableSpace (ShellSequence d) := Shell.upperSigma m
  have hL : L ≤ ambient := Shell.restrictionSigma_le_ambient _ _
  have hU : U ≤ ambient := Shell.restrictionSigma_le_ambient _ _
  have hA : @Measurable _ _ U _
      (E.indicator (fun ω => M ω ^ (8 : ℕ))) := (hM.pow_const _).indicator hE
  have hB : @Measurable _ _ L _ (fun ω => Y ω ^ (4 : ℕ)) := hY.pow_const _
  have hindep := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    hL hU (Shell.indep_lowerSigma_upperSigma hP m) hB hA
  have he (ω : ShellSequence d) :
      E.indicator (fun x => M x ^ (2 : ℕ) * Y x) ω ^ (4 : ℕ) =
        Y ω ^ (4 : ℕ) * E.indicator (fun x => M x ^ (8 : ℕ)) ω := by
    by_cases hw : ω ∈ E
    · simp [Set.indicator_of_mem hw, mul_pow, ← pow_mul, mul_comm]
    · simp [Set.indicator_of_notMem hw]
  simp_rw [he]
  rw [hindep, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4), mul_comm]
  gcongr
  let : MeasurableSpace (ShellSequence d) := ambient
  have hEs : @MeasurableSet _ ambient E := hU _ hE
  let J := E.indicator (fun _ : ShellSequence d => (1 : ℝ≥0∞))
  have hJ : @Measurable _ _ ambient _ J := measurable_const.indicator hEs
  have hMJ (ω : ShellSequence d) : E.indicator (fun x => M x ^ (8 : ℕ)) ω =
      M ω ^ (8 : ℕ) * J ω := by
    by_cases hw : ω ∈ E <;> simp [J, hw]
  have hMM : @Measurable _ _ ambient _ (fun ω => M ω ^ (8 : ℕ)) := (hM.mono hU le_rfl).pow_const _
  have hb := ENNReal.lintegral_mul_le_Lp_mul_Lq P.toMeasure
    (p := 2) (q := 2) Real.HolderConjugate.two_two hMM.aemeasurable hJ.aemeasurable
  have hJe (ω : ShellSequence d) : J ω ^ (2 : ℝ) = J ω := by
    by_cases hw : ω ∈ E <;> simp [J, hw]
  have hme (ω : ShellSequence d) : (M ω ^ (8 : ℕ)) ^ (2 : ℝ) = M ω ^ (16 : ℕ) := by
    rw [ENNReal.rpow_ofNat, ← pow_mul]
  have hJi : ∫⁻ ω, J ω ∂P.toMeasure = P.toMeasure E := by
    change (∫⁻ ω, E.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P.toMeasure) = _
    rw [lintegral_indicator hEs, lintegral_const, Measure.restrict_apply_univ, one_mul]
  simp_rw [hme, hJe, hJi] at hb
  simp_rw [hMJ]
  refine (ENNReal.rpow_le_rpow hb (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  norm_num

end SpontaneousStochasticity.LocalBlock
