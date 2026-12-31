module

import IntermittentField.Provider.existsUnique_isShellResponseC1
public import IntermittentField.Frozen.Defs.IsShellResponseC1

/-! # `existsUnique_isShellResponseC1`

Source: *The intermittent field*, `sections/01-statements.tex:412-414, sections/10-second.tex:59-72,
sections/10-second.tex:88-89`. -/

public section

open MeasureTheory Homogenization Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Lemma 13.2(i) for the shell data (10:59-72, 10:88-89): for a `C²` matrix field `J` and a vector `e`,
the solution `v ∈ H¹₀(D)` of `−Δv = ∇·(J e)` has a unique `C¹(D̄)` representative (zero off `D̄`).
`∇·(J e)` is bounded on `D̄`, so Lemma 13.2(i) gives `G_D(∇·(J e)) ∈ C¹(D̄)`. -/
theorem existsUnique_isShellResponseC1 [NeZero d] (J : Vec d → Mat d) (hJ : ContDiff ℝ 2 J)
    (e : Vec d) : ∃! g : Vec d → ℝ, IsShellResponseC1 (fun x ↦ J x *ᵥ e) g :=
  by exact IntermittentField.Provider.existsUnique_isShellResponseC1 J hJ e

end

end IntermittentField
