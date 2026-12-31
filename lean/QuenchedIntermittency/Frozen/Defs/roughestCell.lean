module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.inviscidCellMatrix

/-! # `roughestCell`

Source: *Quenched intermittency*, `sections/01-statements.tex:305-307`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- `g_N(ξ) = 3^{−N} max_{Q ∈ 𝒞_{−N}(A_*)} |𝔹_Q ξ|` ((e.l.s), `01-statements.tex:307`), at `m = 0`, `ν = 0`.
The cells are indexed by the nonempty finite set `cellIndex d (−N) (−2)` for `N ≥ 2`. -/
@[expose] def roughestCell [NeZero d] (N : ℤ) (_hN : 2 ≤ N) (ξ : Vec d)
    (_hξ : Book.Ch02.vecNorm ξ = 1) (ω : ℤ → ShellField d) : ℝ :=
  (3 : ℝ) ^ (-N) * ⨆ y : cellIndex d (-N) (-2),
    Book.Ch02.vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ξ)

end

end QuenchedIntermittency
