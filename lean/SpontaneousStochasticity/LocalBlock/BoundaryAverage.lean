module

public import SpontaneousStochasticity.LocalBlock.ScoreAverage
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The sum of fine scores on the exterior groups -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open scoped ENNReal

/-- The fourth norm of the exterior score sum, normalized by the number
of interior cells, is at most the bottom fourth moment times the exterior
count fraction. Each group may contribute a different set of fine scores. -/
theorem localBlock_boundaryAverage_le {d : ℕ} {gamma cstar : ℝ} {ι : Type*}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (Creg : ℝ) (hβ₀ : 0 ≤ Creg * Real.sqrt gamma)
    (hβ : Creg * Real.sqrt gamma < 1 / 2) (m : ℤ)
    (ν : {v : ℝ // 0 < v}) (E : Finset ι) (S : ι → Finset (Vec d))
    (N : ℕ) {r : ℝ} (hr : (E.card : ℝ) / (N : ℝ) ≤ r) :
    eLpNorm (fun ω => (N : ℝ)⁻¹ * ∑ i ∈ E, localBlock_scoreAverage hP Creg m ν (S i) ω)
        4 P.toMeasure ≤
      ENNReal.ofReal r * Pairing.localPairingFourthMoment hP Creg m ν := by
  let Y (i : ι) := localBlock_scoreAverage hP Creg m ν (S i)
  let rho := Pairing.localPairingFourthMoment hP Creg m ν
  have he : (fun ω => (N : ℝ)⁻¹ * ∑ i ∈ E, Y i ω) = (N : ℝ)⁻¹ • (∑ i ∈ E, Y i) := by
    funext ω
    rw [Pi.smul_apply, Finset.sum_apply]
    rfl
  change eLpNorm (fun ω => (N : ℝ)⁻¹ * ∑ i ∈ E, Y i ω) 4 P.toMeasure ≤ _
  rw [he, eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hs : eLpNorm (∑ i ∈ E, Y i) 4 P.toMeasure ≤ (E.card : ℝ≥0∞) * rho := by
    refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 4)).trans ?_
    have h := Finset.sum_le_sum (s := E) fun i _ =>
      localBlock_scoreAverage_eLpNorm hP Creg hβ₀ hβ m ν (S i)
    simpa only [Finset.sum_const, nsmul_eq_mul] using h
  calc
    _ ≤ ENNReal.ofReal ((N : ℝ)⁻¹) * ((E.card : ℝ≥0∞) * rho) :=
      mul_le_mul_right hs _
    _ = ENNReal.ofReal ((E.card : ℝ) / (N : ℝ)) * rho := by
      rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal hr) _

end SpontaneousStochasticity.LocalBlock
