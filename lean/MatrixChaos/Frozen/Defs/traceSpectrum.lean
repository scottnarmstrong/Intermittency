module

public import MatrixChaos.Frozen.Defs.qrCone
public import MatrixChaos.Frozen.Defs.qrRate
public import MatrixChaos.Frozen.Defs.qrLevel

/-! # `traceSpectrum`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:481-487`. -/

@[expose] public section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- `T_tr(q) := min {q A(z) - d + I(z) : z ∈ W, I(z) ≤ d}` (e.ch.Ttr), as an infimum in `EReal`
(the set is compact and nonempty for `v > 0`, so the infimum is the attained minimum). -/
noncomputable def traceSpectrum (d : ℕ) [NeZero d] (hd : 2 ≤ d) (v : ℝ)
    (hv : 0 < v) (q : ℝ) : EReal :=
  ⨅ (z : Fin d → ℝ) (_ : z ∈ qrCone d ∧ qrRate d hd v hv z ≤ d),
    ((q * qrLevel d v z - d + qrRate d hd v hv z : ℝ) : EReal)

end MatrixChaos
