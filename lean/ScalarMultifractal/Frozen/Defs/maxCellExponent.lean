module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ScalarMultifractal.Frozen.Defs.cubeCells
public import ScalarMultifractal.Frozen.cubeCells_nonempty

/-! # `maxCellExponent`

Source: *The multifractal structure*, `sections/01-setting.tex:26`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

variable {d : ℕ}

/-- `s_N(μ, V) = max_{Q ∈ 𝒞_{−N}(V)} (−N⁻¹ log₃ μ(Q))` (e.setting.Z, `01-setting.tex:26`) for the triadic
subcells of a window `V ⊆ D`, a finite measure carried by `closure D`, and a positive depth `N` with a
nonempty cell family. A null cell gives `+∞`. -/
@[expose] def maxCellExponent (μ : Measure (Vec d)) [IsFiniteMeasure μ]
    (_hμ : μ (closure (cube (0 : Vec d) 0))ᶜ = 0)
    (z : Fin d → ℤ) (k : ℤ)
    (_hV : cube (latticePt k z) k ⊆ cube (0 : Vec d) 0)
    (N : ℕ) (_hN : 0 < N) (hn : -(N : ℤ) ≤ k) : EReal :=
  (cubeCells z k (-(N : ℤ)) hn).sup' (cubeCells_nonempty z k (-(N : ℤ)) hn) fun Q ↦ -ENNReal.log (μ Q) / ((N * Real.log 3 : ℝ) : EReal)

end

end ScalarMultifractal
