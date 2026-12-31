module

public import AnomalousScaling.Frozen.Defs.cube
public import ScalarMultifractal.Frozen.Defs.cubeCells

/-! # `cellDensityAvg`

Source: *The multifractal structure*, `sections/01-setting.tex:31-35`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

variable {d : ℕ}

/-- `⨍_{Q ∈ 𝒞_n(V)} (m(Q)/|Q|)^q` for the lattice cube `V = 3^k z + □_k`, `n ≤ k`, an order `q > 0`
and a set function `m` with values in `[0, ∞]` (e.setting.EGJ, `01-setting.tex:31`: with `V = A_*` (`z = 0`,
`k = −2`), `n = −N` and `m = μ` this is `E_N(q)`; with `V = I₀` and `m = τ` it is the average of
`(tr 𝕐_P)^q = (τ(P)/|P|)^q` of Theorem 3.3). Computed in `ℝ≥0∞`: `0^q = 0` and `∞^q = ∞` for `q > 0`; the
volume of a cell and the number of cells are positive and finite. In expectations the set function is the cell
mass `Q ↦ tr M_γ(ω)(Q)` (resp. `ξ·M_γ(ω)(Q)ξ`) of the realization; on the positive semidefinite event it is
`traceMeasure` (resp. `slopeEnergyMeasure ξ`) by `traceMeasure_apply` (resp. `slopeEnergyMeasure_apply`). -/
@[expose] def cellDensityAvg (m : Set (Vec d) → ℝ≥0∞) (q : ℝ) (_hq : 0 < q) (z : Fin d → ℤ)
    (k n : ℤ) (h : n ≤ k) : ℝ≥0∞ :=
  (∑ Q ∈ cubeCells z k n h, (m Q / volume Q) ^ q) / ((cubeCells z k n h).card : ℝ≥0∞)

end

end ScalarMultifractal
