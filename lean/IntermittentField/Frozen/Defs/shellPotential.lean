module

public import IntermittentField.Frozen.Defs.shellResponseC1

/-! # `shellPotential`

Source: *The intermittent field*, `sections/01-statements.tex:412-414`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix DivergenceFormProcess.Form
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The vector potential `ψ` of (e.F.psi) for the matrix field `J`: `−Δψ = b`,
`b_a = ∑_l ∂_l J_{la}`, `ψ ∈ H¹₀(D; ℝ^d)`, as its `C¹(D̄)` representative; its component `a` is
`ψ · e_a = v_{e_a} = shellResponseC1 (J e_a)` (`−Δ v_e = ∇·(J e) = b·e`). -/
@[expose] def shellPotential [NeZero d] (J : Vec d → Mat d) (x : Vec d) : Vec d :=
  fun a ↦ shellResponseC1 (fun y ↦ J y *ᵥ Pi.single a 1) x

end

end IntermittentField
