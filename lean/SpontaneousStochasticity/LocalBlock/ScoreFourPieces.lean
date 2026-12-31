module

public import SpontaneousStochasticity.LocalBlock.ScoreBudget
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-! # The four lower-shell contributions to the top score -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Pairing
open scoped ENNReal

/-- Apply the score budget with exactly the four lower-shell terms
from the local block proof. -/
theorem localBlock_scoreFourPieces {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (Creg : ℝ) (hβ₀ : 0 ≤ Creg * Real.sqrt γ) (hβ : Creg * Real.sqrt γ < 1 / 2)
    (m : ℤ) (ν : {v : ℝ // 0 < v}) (E : Set (ShellSequence d)) (hE : MeasurableSet E)
    (f₀ f₁ f₂ f₃ : ShellSequence d → ℝ) (A B₀ B₁ B₂ B₃ : ℝ≥0∞)
    (hbad : (∫⁻ ω, (Eᶜ.indicator (localPairingRandomScore hP Creg m ν 0) ω) ^ (4 : ℕ)
        ∂P.toMeasure) ^ (1 / 4 : ℝ) ≤ A)
    (hgood : ∀ᵐ ω ∂P.toMeasure, ω ∈ E →
      (localPairingRandomScore hP Creg m ν 0 ω).toReal ≤ f₀ ω + f₁ ω + f₂ ω + f₃ ω)
    (h₀ : eLpNorm (E.indicator f₀) 4 P.toMeasure ≤ B₀)
    (h₁ : eLpNorm (E.indicator f₁) 4 P.toMeasure ≤ B₁)
    (h₂ : eLpNorm (E.indicator f₂) 4 P.toMeasure ≤ B₂)
    (h₃ : eLpNorm (E.indicator f₃) 4 P.toMeasure ≤ B₃) :
    localPairingFourthMoment hP Creg m ν ≤ A + B₀ + B₁ + B₂ + B₃ := by
  let f : Fin 4 → ShellSequence d → ℝ := ![f₀, f₁, f₂, f₃]
  let B : Fin 4 → ℝ≥0∞ := ![B₀, B₁, B₂, B₃]
  have hpt : ∀ᵐ ω ∂P.toMeasure, ω ∈ E →
      (localPairingRandomScore hP Creg m ν 0 ω).toReal ≤ ∑ i : Fin 4, f i ω := by
    refine hgood.mono fun ω hω hωE => (hω hωE).trans_eq ?_
    simp only [Fin.sum_univ_succ, f, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero, add_zero]
    ac_rfl
  have hh (i : Fin 4) : eLpNorm (E.indicator (f i)) 4 P.toMeasure ≤ B i := by
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
  have h := localBlock_scoreBudget hP Creg hβ₀ hβ m ν E hE Finset.univ f A B hbad hpt
    (fun i _ => hh i)
  refine h.trans_eq ?_
  simp only [Fin.sum_univ_succ, B, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero, add_zero]
  ac_rfl

end SpontaneousStochasticity.LocalBlock
