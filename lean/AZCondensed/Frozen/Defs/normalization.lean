module

public import AZCondensed.Frozen.Defs.kappa

/-! # `normalization` (Definition 3.1) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- `κ_{d,p} |e'|^p`, the normalization in (3.1) and (9.17). -/
def normalization (e' : Vec d) (p : ℝ) : ℝ := kappa d p * Book.Ch02.vecNorm e' ^ p

end

end AZCondensed
