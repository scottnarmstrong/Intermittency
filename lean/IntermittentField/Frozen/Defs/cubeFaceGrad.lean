module

public import IntermittentField.Frozen.Defs.cubeFaceAvg

/-! # `cubeFaceGrad`

Source: *The intermittent field*, `sections/08-exponents.tex:325`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `P_n∇f` on `cube c n`: `|Q|⁻¹∫_{∂Q} f n_Q dS` in the Fubini form of `inviscidCellMatrix`. -/
@[expose] def cubeFaceGrad (c : Vec d) (n : ℤ) (f : Vec d → ℝ) : Vec d := fun a ↦
  ((3 : ℝ) ^ n)⁻¹ * (cubeFaceAvg c n a (c a + (3 : ℝ) ^ n / 2) f -
    cubeFaceAvg c n a (c a - (3 : ℝ) ^ n / 2) f)

end

end IntermittentField
