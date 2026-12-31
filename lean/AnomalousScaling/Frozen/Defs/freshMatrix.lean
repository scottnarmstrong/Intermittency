module

public import AnomalousScaling.Frozen.existsUnique_freshMatrix

/-! # `freshMatrix` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- The fresh matrix `T_{V,g}(D)` of the cube `V = x + □_l`. -/
def freshMatrix (M : ABKModel d) (x : Vec d) (l : ℤ) (g : ℕ) (D : Set (Vec d))
    (hD : MeasurableSet D ∧ D ⊆ cube x l ∧ 0 < volume D) (ω : ℤ → ShellField d) : Mat d :=
  Classical.choose (existsUnique_freshMatrix M x l g D hD ω)

end

end AnomalousScaling
