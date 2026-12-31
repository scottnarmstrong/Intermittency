module

import AnomalousScaling.Provider.const_isUniformlyElliptic
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic

/-! # `const_isUniformlyElliptic` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- A constant field `σ I`, `σ > 0`, is uniformly elliptic. -/
theorem const_isUniformlyElliptic {σ : ℝ} (hσ : 0 < σ) (U : Set (Vec d)) :
    IsUniformlyElliptic U (fun _ ↦ σ • (1 : Mat d)) :=
  by exact AnomalousScaling.Provider.const_isUniformlyElliptic hσ U

end

end AnomalousScaling
