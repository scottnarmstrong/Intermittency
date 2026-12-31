module

public import Algsuperdiff.Section3.Disorder.Cstar
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev

/-! # `freshC` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- The tensor `C_{i₁i₂i₃i₄}`. -/
def freshC (d : ℕ) (i₁ i₂ i₃ i₄ : Fin d) : ℝ :=
  (((d : ℝ) + 1) * (1 : Mat d) i₁ i₃ * (1 : Mat d) i₂ i₄
      - (1 : Mat d) i₁ i₂ * (1 : Mat d) i₃ i₄ - (1 : Mat d) i₁ i₄ * (1 : Mat d) i₂ i₃) /
    (((d : ℝ) - 1) * ((d : ℝ) + 2))

end

end AnomalousScaling
