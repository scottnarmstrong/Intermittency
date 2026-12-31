module

public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.Design
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.meanFactor

/-! # `designPairLaw`

Source: *The intermittent field*, `sections/01-statements.tex:503`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The law of the pair of tuples computed at the same `Q⃗` (chosen by the design in `□_{s−2}`) from
two independent copies `ω, ω'` of the shells (Theorem 4.4(2), last sentence). -/
@[expose] def designPairLaw {r : ℕ} (M : ABKModel d) (D : Design d r) (s : ℤ)
    (_hs : D.ambient + 2 ≤ s) : Measure ((Fin r → Mat d) × (Fin r → Mat d)) :=
  haveI := neZero_of_model M
  ((Nat.card (cellIndex d D.ambient (s - 2)) : ℝ≥0∞)⁻¹) •
    Measure.sum fun x : cellIndex d D.ambient (s - 2) ↦ Measure.sum fun T ↦ D.law T •
      (M.P.toMeasure.prod M.P.toMeasure).map fun ω ↦
        ((fun j ↦ (meanFactor M s)⁻¹ • cubeMatrix M.nu_pos s 0
          (cube (latticePt D.ambient (x : Fin d → ℤ) + latticePt (D.slot j) (T j : Fin d → ℤ))
            (D.slot j)) ω.1),
         (fun j ↦ (meanFactor M s)⁻¹ • cubeMatrix M.nu_pos s 0
          (cube (latticePt D.ambient (x : Fin d → ℤ) + latticePt (D.slot j) (T j : Fin d → ℤ))
            (D.slot j)) ω.2))

end

end IntermittentField
