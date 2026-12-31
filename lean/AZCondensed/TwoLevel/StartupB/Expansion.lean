module

public import AZCondensed.Frozen.Defs.taylorRemainder
import Mathlib.Tactic.Ring

/-! # Exact signed expansion of the top observation moment -/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace AZCondensed.TwoLevel

/-- Equation (8.8).
The top moment is the sum of the mean, the first variation and the signed remainder. -/
theorem top_moment_expansion {d : ℕ} (M : ABKModel d) (n : ℤ) (e' : Vec d)
    (obs : Observation d n) (p : ℝ) (m L c : ℤ) :
    (observationMoment M n e' obs p m 0).toReal =
      topMeanMoment M n e' obs p m L c + firstVariation M n e' obs p m L c +
        taylorRemainder M n e' obs p m L c := by
  rw [taylorRemainder]
  ring

end AZCondensed.TwoLevel
