module

import AnomalousScaling.Provider.eq_freshMatrix_iff
public import AnomalousScaling.Frozen.Defs.freshMatrix

/-! # `eq_freshMatrix_iff` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- The characterization of `T_{V,g}(D)`. -/
theorem eq_freshMatrix_iff (M : ABKModel d) (x : Vec d) (l : ℤ) (g : ℕ) (D : Set (Vec d))
    (hD : MeasurableSet D ∧ D ⊆ cube x l ∧ 0 < volume D) (ω : ℤ → ShellField d) (T : Mat d) :
    T = freshMatrix M x l g D hD ω ↔ ∀ ξ, matVecMul T ξ = freshAverage M x l g D ω ξ :=
  by exact AnomalousScaling.Provider.eq_freshMatrix_iff M x l g D hD ω T

end

end AnomalousScaling
