module

public import AZCondensed.Frozen.Defs.cube

/-! # `Observation` (Section 3.6 and Section 6)

The common carrier for the choice of cell or increment observation. -/

@[expose] public section

open Homogenization

namespace AZCondensed

/-- At scale `n`, `none` denotes a cell observation and `some rv` an increment
with radius `3^(n-2) < r ≤ 3^(n-1)` and offset `υ ∈ □_0`. -/
abbrev Observation (d : ℕ) (n : ℤ) : Type :=
  Option {rv : ℝ × Vec d // (3 : ℝ) ^ (n - 2) < rv.1 ∧ rv.1 ≤ (3 : ℝ) ^ (n - 1) ∧ rv.2 ∈ cube 0 0}

end AZCondensed
