module

public import AnomalousScaling.Frozen.Defs.cellMatrix

/-! Proof of the theorem `eq_cellMatrix_iff`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

noncomputable section

variable {d : ℕ}

theorem eq_cellMatrix_iff [NeZero d] {ν : ℝ} (hν : 0 < ν) {n l : ℤ} (hl : n + 2 ≤ l)
    {z z' : Fin d → ℤ} (hz : z' - z ∈ cellIndex d n (l - 2)) (ω : ℤ → ShellField d)
    (Q : Mat d) : Q = cellMatrix hν hl hz ω ↔
      ∀ ξ, matVecMul Q ξ = cubeAverage hν l ((3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) ω
        (cube ((3 : ℝ) ^ n • fun i ↦ (z' i : ℝ)) n) ξ := by
  have h := Classical.choose_spec (existsUnique_cellMatrix hν hl hz ω)
  exact ⟨fun hQ ↦ hQ ▸ h.1, h.2 Q⟩

end

end AnomalousScaling.Provider
