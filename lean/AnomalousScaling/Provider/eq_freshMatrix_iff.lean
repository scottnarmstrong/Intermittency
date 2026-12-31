module

public import AnomalousScaling.Frozen.Defs.freshMatrix

/-! Proof of the theorem `eq_freshMatrix_iff`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

noncomputable section

variable {d : ℕ}

theorem eq_freshMatrix_iff (M : ABKModel d) (x : Vec d) (l : ℤ) (g : ℕ) (D : Set (Vec d))
    (hD : MeasurableSet D ∧ D ⊆ cube x l ∧ 0 < volume D) (ω : ℤ → ShellField d) (T : Mat d) :
    T = freshMatrix M x l g D hD ω ↔ ∀ ξ, matVecMul T ξ = freshAverage M x l g D ω ξ := by
  have h := Classical.choose_spec (existsUnique_freshMatrix M x l g D hD ω)
  exact ⟨fun hT ↦ hT.symm ▸ h.1, fun hT ↦ h.2 T hT⟩

end

end AnomalousScaling.Provider
