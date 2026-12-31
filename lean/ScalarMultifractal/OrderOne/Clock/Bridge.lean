module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.structureFunction
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Prelim.Pullback.Haar

/-!
# The observables of AZ and *The intermittent field* agree at every positive order

`structureFn_eq_structureFunction` of *The intermittent field* is stated for `p ≥ 2`. *The multifractal
structure* uses the orders `p ≥ 1` (`sections/06-pressure.tex:12`: "Lemma 3.4 of [AZ] holds for every real
`p > 0`").
-/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace ScalarMultifractal.OrderOne.Clock

/-- `𝒮_p(m; n)` is AZ's structure function, for every order `p > 0` and every rotation invariant law. -/
theorem structureFn_eq_structureFunction_of_pos {d : ℕ} (M : ABKModel d) (hrot : IsRotationInvariant M)
    {n m : ℤ} (hm : n + 2 ≤ m) {e e' : Vec d} (he : Book.Ch02.vecNorm e = 1)
    (he' : Book.Ch02.vecNorm e' = 1) {p : ℝ} (hp : 0 < p) :
    structureFn M e' p m n hm = structureFunction M n e e' p m :=
  (structureFunction_eq_cellAvg_of_pos M hrot hm he he' hp).symm

end ScalarMultifractal.OrderOne.Clock
