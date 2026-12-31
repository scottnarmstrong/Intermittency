module

public import SpontaneousStochasticity.LocalBlock.IidCellMatrices
public import SpontaneousStochasticity.LocalBlock.GroupCenters
import SpontaneousStochasticity.Shell.Actions

/-! # The truncated matrix average on physical child centers -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions

/-- Average a reference raw matrix observable over the stated physical
child centers using the sample translation action. -/
@[expose] noncomputable def localBlock_physicalMatrixAverage {d : ℕ}
    (Z : Finset (Vec d)) (M : ShellSequence d → Mat d) (ω : ShellSequence d) : Mat d :=
  ((Z.card : ℝ)⁻¹) • (∑ y ∈ Z, M (ShellField.translateSequence y ω))

/-- The complete child average of an interior parent is the translate
of the reference parent average. This holds on the full sample carrier. -/
theorem localBlock_physicalMatrixAverage_translate {d : ℕ}
    (Z : Finset (Vec d)) (M : ShellSequence d → Mat d) (z : Vec d) :
    localBlock_physicalMatrixAverage (Z.image (· + z)) M =
      localBlock_physicalMatrixAverage Z M ∘ ShellField.translateSequence z := by
  classical
  funext ω
  simp only [localBlock_physicalMatrixAverage, Function.comp_apply,
    Finset.card_image_of_injective _ (add_left_injective z)]
  rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  funext l
  apply ShellField.ext
  intro x
  simp only [ShellField.translateSequence_apply, ShellField.translate_apply, add_assoc]

/-- Passing between lattice indices and physical child centers does
not change the size or the value of the average. -/
theorem localBlock_physicalMatrixAverage_image {d : ℕ} (b : ℝ) (hb : b ≠ 0)
    (S : Finset (Fin d → ℤ)) (M : ShellSequence d → Mat d) (ω : ShellSequence d) :
    let y (a : Fin d → ℤ) : Vec d := b • fun i => (a i : ℝ)
    localBlock_physicalMatrixAverage (S.image y) M ω =
      ((S.card : ℝ)⁻¹) • (∑ l ∈ S, M (ShellField.translateSequence (y l) ω)) := by
  classical
  intro y
  have hy : Function.Injective y := by
    intro l l' h
    funext i
    have hh := congrFun h i
    change b * (l i : ℝ) = b * (l' i : ℝ) at hh
    exact_mod_cast mul_left_cancel₀ hb hh
  rw [localBlock_physicalMatrixAverage, Finset.card_image_of_injective _ hy,
    Finset.sum_image (fun _ _ _ _ h => hy h)]

end SpontaneousStochasticity.LocalBlock
