module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Weighted.Children.TreeChild
public import IntermittentField.Frozen.Defs.cubeMatrix

/-! # `Moments.windowCellAvg`

Source: *Quenched intermittency*, `sections/03-moments.tex:78-81, sections/03-moments.tex:90-94`. -/

@[expose] public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.Moments

variable {d : ℕ} [NeZero d]

/-- The window's cell average `A_w`, the average of `|𝔹_{□_m,Q} ξ|^p` over `Q ∈ 𝒞_n(I_w)`, for a window of
scale at least `n + 2` whose inner cube lies in `□_m` (Proposition 5.4(b), (e.mom.multi)). -/
noncomputable def windowCellAvg (M : ABKModel d) (n m : ℤ) (p : ℝ)
    (w : Window d) (_hl : n + 2 ≤ w.scale) (_hI : cube w.centre (w.scale - 2) ⊆ cube 0 m) (ξ : Vec d)
    (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ENNReal.ofReal (cellAvg {y : Fin d → ℤ | latticePt n y ∈ cube w.centre (w.scale - 2)} fun y ↦
    vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ) ^ p)

end QuenchedIntermittency.Moments
