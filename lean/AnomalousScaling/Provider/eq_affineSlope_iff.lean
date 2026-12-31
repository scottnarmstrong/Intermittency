module

public import AnomalousScaling.Frozen.Defs.affineSlope

/-! Proof of the theorem `eq_affineSlope_iff`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

noncomputable section

variable {d : ℕ}

theorem eq_affineSlope_iff (U : Set (Vec d)) (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (w : ScalarL2 U) (g : Vec d) :
    g = affineSlope U hU w ↔ ∃ c : ℝ, Algsuperdiff.Section4.Support.IsAffineMinimizer U w c g := by
  have h := Classical.choose_spec (existsUnique_affineSlope hU w)
  exact ⟨fun hg ↦ hg ▸ h.1, h.2 g⟩

end

end AnomalousScaling.Provider
