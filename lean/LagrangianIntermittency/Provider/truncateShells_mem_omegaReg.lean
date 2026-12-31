module

public import SpontaneousStochasticity.Frozen.Defs.OmegaReg
public import LagrangianIntermittency.Frozen.Defs.truncateShells

/-! Proof of the theorem `LagrangianIntermittency.truncateShells_mem_omegaReg`
(`sections/01-statements.tex:74-76, sections/07-diffusion.tex:9-11`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Provider

variable {d : ℕ}

theorem truncateShells_mem_omegaReg {γ : ℝ} (m : ℤ) {ω : ℤ → ShellField d}
    (hω : ω ∈ OmegaReg d γ) : truncateShells m ω ∈ OmegaReg d γ := by
  obtain ⟨A, hA, h⟩ := hω
  refine ⟨A, hA, fun k n ↦ ?_⟩
  by_cases hn : n ≤ m
  · simpa [truncateShells, hn] using h k n
  · have h0 : truncateShells m ω n = zeroShell := by simp [truncateShells, hn]
    simp only [h0]
    have hv : ∀ x, (zeroShell : ShellField d) x = 0 := fun _ ↦ rfl
    have hd : ∀ x, (zeroShell : ShellField d).deriv x = 0 := fun _ ↦ rfl
    have hz : ShellField.matrixDerivativeNorm (0 : ShellField.MatrixDerivative d) = 0 := by
      unfold ShellField.matrixDerivativeNorm ShellField.matrixDerivativeNormValueSet
      have hset : Set.range (ShellField.matrixDerivativeNormValue
          (0 : ShellField.MatrixDerivative d)) = {0} := by
        ext r
        constructor
        · rintro ⟨o, rfl⟩
          cases o <;> simp [ShellField.matrixDerivativeNormValue, Book.Ch02.matrixOperatorNorm]
        · rintro rfl
          exact ⟨none, rfl⟩
      rw [hset, csSup_singleton]
    simp only [hv, hd, hz, sub_zero, zero_div]
    refine le_trans ?_ (by positivity)
    simp
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    apply Real.sSup_nonpos
    rintro r (rfl | ⟨a, b, -, rfl⟩) <;> simp

end LagrangianIntermittency.Provider
