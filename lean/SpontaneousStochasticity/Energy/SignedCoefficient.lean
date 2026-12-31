module

public import SpontaneousStochasticity.Interfaces.Compare
public import SpontaneousStochasticity.Blocks.FieldClass
import SpontaneousStochasticity.Grad.AdjointField

/-! # The orientation of the retained stationary skew field -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization MeasureTheory Interfaces.Compare

/-- Transposition of the molecular coefficient changes only the sign of
the skew field. The stationary skew-field class is preserved. -/
theorem block_skew_orient {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (adjoint : Bool) :
    let κs := fun ω x => comparisonOrient adjoint (κ ω x)
    Blocks.IsStationarySkewField P κs ρ ∧
      ∀ ω x, comparisonOrient adjoint (ν • (1 : Mat d) + κ ω x) = ν • (1 : Mat d) + κs ω x := by
  intro κs
  cases adjoint with
  | false => exact ⟨hκ, fun _ _ => rfl⟩
  | true =>
    have he : κs = fun ω x => -κ ω x := by
      funext ω x
      exact hκ.2.2.1 ω x
    refine ⟨he.symm ▸ Grad.stationarySkewField_neg hκ, fun ω x => ?_⟩
    change (ν • (1 : Mat d) + κ ω x).transpose = ν • (1 : Mat d) + (κ ω x).transpose
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]

end SpontaneousStochasticity.Energy
