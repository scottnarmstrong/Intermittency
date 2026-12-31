module

public import AnomalousScaling.Frozen.Defs.residueScale
import Mathlib.Tactic.Linarith

/-! Proof of the theorem `residueScale_step`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

noncomputable section

variable {d : ℕ}

theorem residueScale_step {n h : ℤ} (r : Fin h.toNat) {j b : ℕ} (hb : j + 1 ≤ b) :
    n + 2 ≤ residueScale n h r ((b : ℤ) - 1 - j) ∧
      residueScale n h r ((b : ℤ) - 1 - j) ≤ residueScale n h r ((b : ℤ) - 1) ∧
      residueScale n h r ((b : ℤ) - 1) ≤ residueScale n h r b := by
  have hh : 0 ≤ h := by have := r.2; omega
  have h1 : 0 ≤ ((b : ℤ) - 1 - j) * h := Int.mul_nonneg (by omega) hh
  simp only [residueScale]
  refine ⟨by omega, ?_, ?_⟩ <;> nlinarith

end

end AnomalousScaling.Provider
