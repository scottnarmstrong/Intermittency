module

import AnomalousScaling.Provider.existsUnique_freshMatrix
public import AnomalousScaling.Frozen.Defs.freshAverage

/-! # `existsUnique_freshMatrix` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- Well-definedness of the fresh matrix: `ξ ↦ (∇F(V, ξ, (k_l − k_{l−g})ξ; σ̄_{l−g} I) − ξ)_D`
is linear, for measurable `D ⊆ V` with `|D| > 0`. -/
theorem existsUnique_freshMatrix (M : ABKModel d) (x : Vec d) (l : ℤ) (g : ℕ)
    (D : Set (Vec d)) (hD : MeasurableSet D ∧ D ⊆ cube x l ∧ 0 < volume D)
    (ω : ℤ → ShellField d) :
    ∃! T : Mat d, ∀ ξ, matVecMul T ξ = freshAverage M x l g D ω ξ :=
  by exact AnomalousScaling.Provider.existsUnique_freshMatrix M x l g D hD ω

end

end AnomalousScaling
