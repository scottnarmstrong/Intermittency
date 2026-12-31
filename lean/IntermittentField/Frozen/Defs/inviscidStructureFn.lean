module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.neZero_of_model
public import IntermittentField.Frozen.Defs.inviscidCellMatrix

/-! # `inviscidStructureFn`

Source: *The intermittent field*, `sections/01-statements.tex:206-211`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `𝒮⁰_p(N)` (Definition 3.2, `01-statements.tex:208`): the structure function (e.cells.S) at `ν = 0`, outer
scale `0` and cells of scale `−N`; it depends only on the depth `N = m − n ≥ 2` (`inviscidStructureFn_eq`). -/
@[expose] def inviscidStructureFn (M : ABKModel d) (e' : Vec d) (p : ℝ) (N : ℤ) (_hN : 2 ≤ N) :
    ℝ≥0∞ :=
  haveI := neZero_of_model M
  ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦
    Book.Ch02.vecNorm (matVecMul (matTranspose
      (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p) ∂M.P.toMeasure

end

end IntermittentField
