module

public import IntermittentField.Frozen.Defs.shellPotential

/-! # `compositionPotential`

Source: *The intermittent field*, `sections/01-statements.tex:418, sections/10-second.tex:88`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix DivergenceFormProcess.Form
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `z_c = ψ₁ · ∇v_{0,e}` (`01-statements.tex:418`, `10:88`), for the fields `J₀`, `J₁`: `C₀₁ e = ∇z_c`
(e.F.coefficients), and `C₁₀ e = ∇(compositionPotential J₁ J₀ e)`. -/
@[expose] def compositionPotential [NeZero d] (J₀ J₁ : Vec d → Mat d) (e : Vec d) (x : Vec d) : ℝ :=
  ∑ a, shellPotential J₁ x a * fderiv ℝ (shellResponseC1 fun y ↦ J₀ y *ᵥ e) x (Pi.single a 1)

end

end IntermittentField
