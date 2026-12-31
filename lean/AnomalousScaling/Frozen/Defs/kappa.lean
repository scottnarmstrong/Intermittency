module

public import AnomalousScaling.Frozen.Defs.haarO
public import AnomalousScaling.Frozen.Defs.firstCoordVec
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `kappa` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- `κ_{d,p} = ∫_{O(d)} |Re₁·e₁|^p dR`. -/
def kappa (d : ℕ) (p : ℝ) : ℝ :=
  ∫ R, |vecDot (matVecMul R.1 (firstCoordVec d)) (firstCoordVec d)| ^ p ∂haarO d

end

end AnomalousScaling
