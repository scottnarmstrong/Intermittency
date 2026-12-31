module

public import AZCondensed.Frozen.Defs.homogenizationAtom
public import AZCondensed.Frozen.Defs.cube
public import AZCondensed.Frozen.Defs.cellIndex
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # `homogenizationError` (Section 2.1 and Section 3.2) -/

@[expose] public section

open Homogenization

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The coarse-grained error `𝓔_{s,∞,2}(Q;a,σ)` with `Q = z + □_m`, `s > 0` and
`σ > 0`. The summation depth `n = m - l` runs through all nonnegative integers,
and the inner supremum is over the finite translated partition at scale `l`.
In the setting of the paper, with `sym a = νI`, `ν > 0`, and `a` bounded near `Q`, the weighted series is
summable. -/
def homogenizationError (z : Vec d) (m : ℤ) (s : ℝ) (a : CoeffField d) (σ : ℝ) : ℝ :=
  Real.sqrt ((1 - (3 : ℝ) ^ (-2 * s)) *
    ∑' n : ℕ, (3 : ℝ) ^ (-2 * s * (n : ℝ)) *
      ⨆ i : {i // i ∈ cellIndex d (m - (n : ℤ)) m},
        homogenizationAtom
          (cube (z + (3 : ℝ) ^ (m - (n : ℤ)) • fun j ↦ (i.1 j : ℝ))
            (m - (n : ℤ))) a σ)

end

end AZCondensed
