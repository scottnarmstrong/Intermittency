module

public import Algsuperdiff.Section3.Disorder.Cstar
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev

/-! # `residueScale` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- The scale `m_a = L₀ + r + a h`, `L₀ = n + 2`, of the residue `r` (Definition 3.3(b)). -/
def residueScale (n h : ℤ) (r : ℕ) (a : ℤ) : ℤ := n + 2 + r + a * h

end

end AnomalousScaling
