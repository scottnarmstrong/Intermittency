module

public import MatrixChaos.Frozen.Defs.spectraK
public import MatrixChaos.Frozen.Defs.qrDrift

/-! # `qrRate`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:478`. -/

@[expose] public section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- `I(z) := |z - ℓ|² / (2k)` (`01-statements.tex:478`). -/
noncomputable def qrRate (d : ℕ) (hd : 2 ≤ d) (v : ℝ) (_hv : 0 < v)
    (z : Fin d → ℝ) : ℝ :=
  (z - qrDrift d hd v) ⬝ᵥ (z - qrDrift d hd v) / (2 * spectraK d hd v)

end MatrixChaos
