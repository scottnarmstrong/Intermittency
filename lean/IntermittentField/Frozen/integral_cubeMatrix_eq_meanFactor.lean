module

import IntermittentField.Provider.integral_cubeMatrix_eq_meanFactor
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.meanFactor

/-! # `integral_cubeMatrix_eq_meanFactor`

Source: *The intermittent field*, `sections/01-statements.tex:491-510`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The characterization of `b_s`: `𝔹_{□_s,□_{s−2}}` is integrable, and `b_s` is the only number
with `E 𝔹_{□_s,□_{s−2}} = b_s I`. -/
theorem integral_cubeMatrix_eq_meanFactor (M : ABKModel d) (s : ℤ) :
    haveI := neZero_of_model M
    Integrable (fun ω ↦ cubeMatrix M.nu_pos s 0 (cube 0 (s - 2)) ω) M.P.toMeasure ∧
      ∀ b : ℝ, ∫ ω, cubeMatrix M.nu_pos s 0 (cube 0 (s - 2)) ω ∂M.P.toMeasure =
        b • (1 : Mat d) ↔ b = meanFactor M s :=
  by exact IntermittentField.Provider.integral_cubeMatrix_eq_meanFactor M s

end

end IntermittentField
