module

public import AnomalousScaling.Frozen.Defs.freshAverage
import AnomalousScaling.Model.BlockLinear.FreshMatrix

/-! Proof of the theorem `existsUnique_freshMatrix`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

noncomputable section

variable {d : ℕ}

theorem existsUnique_freshMatrix (M : ABKModel d) (x : Vec d) (l : ℤ) (g : ℕ)
    (D : Set (Vec d)) (hD : MeasurableSet D ∧ D ⊆ cube x l ∧ 0 < volume D)
    (ω : ℤ → ShellField d) :
    ∃! T : Mat d, ∀ ξ, matVecMul T ξ = freshAverage M x l g D ω ξ := by
  exact Model.existsUnique_freshMatrix M x l g D hD ω
    (const_isUniformlyElliptic (Annealed.sigmaBar M (l - g)).2 _)
    (memLp_freshForcing x l g ω)

end

end AnomalousScaling.Provider
