module

public import AnomalousScaling.Frozen.Defs.innerMatrix

/-! Proof of the theorem `eq_innerMatrix_iff`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

noncomputable section

variable {d : ℕ}

theorem eq_innerMatrix_iff [NeZero d] {ν : ℝ} (hν : 0 < ν) (l : ℤ) (x : Vec d) (ω : ℤ → ShellField d)
    (Q : Mat d) : Q = innerMatrix hν l x ω ↔
      ∀ ξ, matVecMul Q ξ = cubeAverage hν l x ω (cube x (l - 2)) ξ := by
  have h := Classical.choose_spec (existsUnique_innerMatrix hν l x ω)
  exact ⟨fun hQ ↦ hQ ▸ h.1, h.2 Q⟩

end

end AnomalousScaling.Provider
