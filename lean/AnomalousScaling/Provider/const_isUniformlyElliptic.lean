module

public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
import AnomalousScaling.Model.BlockTyping.Basic

/-! Proof of the theorem `const_isUniformlyElliptic`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

noncomputable section

variable {d : ℕ}

theorem const_isUniformlyElliptic {σ : ℝ} (hσ : 0 < σ) (U : Set (Vec d)) :
    IsUniformlyElliptic U (fun _ ↦ σ • (1 : Mat d)) := by
  exact Model.const_isUniformlyElliptic hσ U

end

end AnomalousScaling.Provider
