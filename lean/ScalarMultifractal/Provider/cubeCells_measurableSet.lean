module

public import AnomalousScaling.Model.Core.Facts
public import ScalarMultifractal.Frozen.Defs.cubeCells

/-! Proof of `ScalarMultifractal.cubeCells_measurableSet` (`sections/01-setting.tex:24-28`). -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace ScalarMultifractal.Provider

noncomputable section

variable {d : ℕ}

/-- Every cell of `𝒞_n(V)` is a Borel set (an open cube; this is a condition in the definition of `partitionExponent`
in *Matrix multiplicative chaos*). -/
theorem cubeCells_measurableSet (z : Fin d → ℤ) (k n : ℤ) (h : n ≤ k) :
    ∀ Q ∈ cubeCells z k n h, MeasurableSet Q := by
  intro Q hQ
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hQ
  exact measurableSet_cube _ _

end

end ScalarMultifractal.Provider
