module

public import SpontaneousStochasticity.LocalBlock.ScoreAverage
public import SpontaneousStochasticity.LocalBlock.CellNeighbors
import SpontaneousStochasticity.LocalBlock.NeighborTranslation
import SpontaneousStochasticity.Pairing.Stationarity

/-! # The finite union of fine centers for a group of children -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions

/-- All fine centers whose pairing support cube meets one of the
assigned child cubes. The union counts each fine center once. -/
@[expose] noncomputable def localBlock_groupNeighbors {d : ℕ} (m k : ℤ)
    (Z : Finset (Vec d)) : Finset (Vec d) := by
  classical
  exact Z.biUnion fun z => (localBlock_fineNeighbors m k z).image
    (fun l => (3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ))

/-- The selected fine centers shift exactly when the child list is
translated by a fine-lattice vector. -/
theorem localBlock_groupNeighbors_translate {d : ℕ} (m k : ℤ) (Z : Finset (Vec d))
    (v : Fin d → ℤ) :
    let w : Vec d := (3 : ℝ) ^ (m - 1) • fun i => (v i : ℝ)
    localBlock_groupNeighbors m k (Z.image (· + w)) =
      (localBlock_groupNeighbors m k Z).image (· + w) := by
  intro w
  classical
  ext x
  simp only [localBlock_groupNeighbors, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, l, hl, rfl⟩
    rw [localBlock_fineNeighbors_translate m k z v, Finset.mem_map] at hl
    obtain ⟨a, ha, e⟩ := hl
    subst l
    exact ⟨_, ⟨z, hz, a, ha, rfl⟩, localBlock_fineCenter_add _ _ _ |>.symm⟩
  · rintro ⟨_, ⟨z, hz, a, ha, rfl⟩, rfl⟩
    refine ⟨z + w, ⟨z, hz, rfl⟩, a + v, ?_, localBlock_fineCenter_add _ _ _⟩
    rw [localBlock_fineNeighbors_translate m k z v]
    exact Finset.mem_map.mpr ⟨a, ha, rfl⟩

/-- The average of the fine scores is exactly covariant under translation
of the finite list, on the full carrier. -/
theorem localBlock_scoreAverage_translate {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (Creg : ℝ) (m : ℤ) (ν : {v : ℝ // 0 < v}) (S : Finset (Vec d)) (z : Vec d) :
    localBlock_scoreAverage hP Creg m ν (S.image (· + z)) =
      localBlock_scoreAverage hP Creg m ν S ∘ ShellField.translateSequence z := by
  funext ω
  rw [Function.comp_apply, localBlock_scoreAverage, localBlock_scoreAverage]
  rw [Finset.card_image_of_injective S (add_left_injective z),
    Finset.sum_image (fun _ _ _ _ he => add_right_cancel he)]
  simp_rw [Pairing.localPairingRandomScore_translate]

end SpontaneousStochasticity.LocalBlock
