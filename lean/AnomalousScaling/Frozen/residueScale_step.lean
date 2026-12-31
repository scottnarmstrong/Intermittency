module

import AnomalousScaling.Provider.residueScale_step
public import AnomalousScaling.Frozen.Defs.residueScale

/-! # `residueScale_step` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- The scales `L' = m_{b−1−j} ≤ L = m_{b−1} ≤ m = m_b` of a step `b ≥ j + 1` of a residue
satisfy `L₀ ≤ L'` (the typing hypothesis of the block definitions). -/
theorem residueScale_step {n h : ℤ} (r : Fin h.toNat) {j b : ℕ} (hb : j + 1 ≤ b) :
    n + 2 ≤ residueScale n h r ((b : ℤ) - 1 - j) ∧
      residueScale n h r ((b : ℤ) - 1 - j) ≤ residueScale n h r ((b : ℤ) - 1) ∧
      residueScale n h r ((b : ℤ) - 1) ≤ residueScale n h r b :=
  by exact AnomalousScaling.Provider.residueScale_step r hb

end

end AnomalousScaling
