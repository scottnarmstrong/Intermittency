module

public import SpontaneousStochasticity.Gain.ClippedData
import SpontaneousStochasticity.Gain.TruncationError
import Mathlib.Tactic.Positivity

/-! # The uniform square-root variance error for clipping -/

public section

namespace SpontaneousStochasticity.Gain

open Homogenization Homogenization.Book.Ch02 MeasureTheory Interfaces
open scoped ENNReal

/-- The uniform exponential clipping estimate on projected forcings.
Conditional on `e.comparison.tail` and `p.comparison.field` (variance). -/
theorem comparison_projected_clipping_tail_cond
    (h_tail : Compare.comparisonTailStmt)
    (h_variance : Compare.comparisonFieldVarianceStmt)
    (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    ∃ C c δ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ δ ≤ 1 / 32 ∧
    ∀ gamma c1 : ℝ, 0 < gamma → gamma ≤ δ →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
      (ν : {v : ℝ // 0 < v}) (m h0 : ℤ),
      Compare.IsComparisonBlock gamma c1 h0 →
      ∀ ψ, Compare.IsComparisonBump ψ →
      let h := Blocks.blockWidth c1 gamma
      let σ : ℝ := effectiveDiffusivity P hP m ν
      let B := Blocks.normalizedUpperBlock P hP ν m h h0
      let ρ := Compare.comparisonRadius hd
      let Btr := Compare.clippedComparisonSkew hd ψ B
      ∀ (hBtr : StronglyMeasurable (Grad.shellSkewOperator Btr)) (hρ : 0 ≤ ρ)
        (hbound : ∀ ω, ‖Grad.shellSkewOperator Btr ω‖ ≤ ρ),
      ∀ e : Vec d, ‖HilbertVec.ofVec e‖ = 1 →
      let M := comparisonMultiplication (P := P) hBtr hρ hbound
      let b := comparisonForcing M e
      let μ := Compare.comparisonVariance gamma cstar σ m h h0
      |Real.sqrt (‖b‖ ^ 2) - Real.sqrt μ| ≤ C * Real.exp (-c / (c1 * Real.sqrt gamma)) := by
  obtain ⟨C, csg, δ, hC, hcsg, hδ, hδle, htail⟩ := h_tail d cstar hd hcstar
  let ρ := Compare.comparisonRadius hd
  let c := if 0 < ρ then csg * ρ ^ 2 / 4 else 1
  have hc : 0 < c := by
    dsimp only [c]
    split <;> positivity
  refine ⟨C, c, δ, hC, hc, hδ, hδle, ?_⟩
  intro gamma c1 hg hgδ P hP ν m h0 hblock ψ hψ
  dsimp only
  intro hBtr hρ hbound e he
  let h := Blocks.blockWidth c1 gamma
  let B := Blocks.normalizedUpperBlock P hP ν m h h0
  let Btr := Compare.clippedComparisonSkew hd ψ B
  let M := comparisonMultiplication (P := P) hBtr hρ hbound
  let b := comparisonForcing M e
  let μ := Compare.comparisonVariance gamma cstar (effectiveDiffusivity P hP m ν) m h h0
  let E := C * Real.exp (-c / (c1 * Real.sqrt gamma))
  obtain ⟨hf, hμ⟩ := h_variance d gamma cstar c1 P hP ν m h0 hblock e he
  have ht : eLpNorm (fun ω => matrixFrobeniusNorm (Btr ω 0 - B ω 0)) 2 P.toMeasure ≤
      ENNReal.ofReal E := by
    by_cases hr : 0 < ρ
    · have htail' := (htail gamma c1 hg hgδ P hP ν m h0 hblock ψ hψ) 2 one_le_two (by norm_num)
      have heq : -(csg * ρ ^ 2 / 4) / (c1 * Real.sqrt gamma) =
          -csg * ρ ^ 2 / (2 * 2 * c1 * Real.sqrt gamma) := by
        ring
      dsimp only [E, c]
      rw [ite_eq_left hr, heq]
      simpa only [ENNReal.ofReal_ofNat] using htail'.2.2
    · have hz : ρ = 0 := le_antisymm (le_of_not_gt hr) hρ
      have hB : Btr = B := by
        funext ω x
        change ψ (matrixFrobeniusNorm (B ω x) / ρ) • B ω x = _
        rw [hz, div_zero, hψ.2.2.1 0 ⟨le_rfl, by norm_num⟩, one_smul]
      rw [hB]
      have hzero : matrixFrobeniusNorm (0 : Mat d) = 0 := by
        simp [matrixFrobeniusNorm, matrixFrobeniusNormSq]
      simp only [sub_self, hzero]
      change eLpNorm (0 : ShellSequence d → ℝ) 2 P.toMeasure ≤ _
      rw [eLpNorm_zero]
      exact zero_le
  have hdiff := comparison_truncation_error hBtr hρ hbound e he hf
    (show 0 ≤ E from mul_nonneg hC.le (Real.exp_pos _).le) ht
  change μ = _ at hμ
  change |Real.sqrt (‖b‖ ^ 2) - Real.sqrt μ| ≤ E
  rw [hμ, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact hdiff

end SpontaneousStochasticity.Gain
