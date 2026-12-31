module

public import AnomalousScaling.Frozen.Defs.kappa

/-! # `normalization` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- `B_p = κ_{d,p} |e'|^p`. -/
def normalization (e' : Vec d) (p : ℝ) : ℝ := kappa d p * Book.Ch02.vecNorm e' ^ p

end

end AnomalousScaling
