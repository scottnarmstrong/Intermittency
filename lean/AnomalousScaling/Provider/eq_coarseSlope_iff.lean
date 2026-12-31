module

public import AnomalousScaling.Frozen.Defs.coarseSlope

/-! Proof of the theorem `eq_coarseSlope_iff`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

noncomputable section

variable {d : ℕ}
variable {n L' L m : ℤ}

theorem eq_coarseSlope_iff (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) (S : Mat d) :
    S = coarseSlope M hs i ω ↔ ∀ ξ, matVecMul S ξ = affineSlope (cube (latticePt n i.1.2) L')
      (cube_isDomain _ L') (coarseCorrection M hs i ω ξ) := by
  have h := Classical.choose_spec (existsUnique_coarseSlope M hs i ω)
  exact ⟨fun hS ↦ hS.symm ▸ h.1, fun hS ↦ h.2 S hS⟩

end

end AnomalousScaling.Provider
