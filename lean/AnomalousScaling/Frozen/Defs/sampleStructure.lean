module

public import AnomalousScaling.Frozen.Defs.rotStructure

/-! # `sampleStructure` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- `S_m(p) = ∫_{O(d)} S_{m,R}(p) dR`. -/
def sampleStructure (M : ABKModel d) (n : ℤ) (e e' : Vec d) (p : ℝ) (m : ℤ)
    (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ∫⁻ R, ENNReal.ofReal (rotStructure M n e e' p m R ω) ∂haarO d

end

end AnomalousScaling
