module

import MatrixChaos.Provider.partitionRate_exactLevelSet
public import MatrixChaos.Frozen.Defs.exactLevelSet
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.packingDim
public import MatrixChaos.Frozen.Defs.lowerPartitionRate
public import MatrixChaos.Frozen.Defs.upperPartitionRate
public import MatrixChaos.Frozen.Defs.openCube
public import MatrixChaos.Frozen.Defs.cubeCells
public import MatrixChaos.Frozen.openCube_isOpen
public import MatrixChaos.Frozen.cubeCells_nonempty
public import MatrixChaos.Frozen.cubeCells_measurableSet
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # `partitionRate_exactLevelSet`

Source: *Matrix multiplicative chaos*, Lemma 12.3, `sections/12-spectra.tex:27-33`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Lemma 12.3 (`12-spectra.tex:27-31`), partition rates and the dimensions of exact level sets. -/
theorem partitionRate_exactLevelSet (hd : 2 ≤ d) (a : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsLocallyFiniteMeasure μ] (α : ℝ)
    {q : ℝ} (hq : q ≠ 0) :
    let E := exactLevelSet μ α (openCube a r hr) (openCube_isOpen a r hr)
    let T := ((q * α : ℝ) : EReal) - lowerPartitionRate μ q (cubeCells a r hr) hq
      1 (by decide) (fun N _ => cubeCells_nonempty a r hr N)
        (fun N _ => cubeCells_measurableSet a r hr N)
    packingDim E ≤ T ∧ (T < 0 → E = ∅) ∧
      (E.Nonempty → upperPartitionRate μ q (cubeCells a r hr) hq
        1 (by decide) (fun N _ => cubeCells_nonempty a r hr N)
          (fun N _ => cubeCells_measurableSet a r hr N) ≤
        ((q * α : ℝ) : EReal) - hausdorffDim E) :=
  by exact MatrixChaos.Provider.partitionRate_exactLevelSet hd a hr μ α hq

end MatrixChaos
