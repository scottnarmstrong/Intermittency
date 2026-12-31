module

public import AZCondensed.Frozen.Defs.observationVector
public import AZCondensed.Frozen.Defs.IsRotationInvariant
import AZCondensed.Slopes.BandRowB.Stationarity
import AZCondensed.Prelim.Cubes.Geometry

/-! # Translation between arbitrary observation centres. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace AZCondensed.Slopes

variable {d : ℕ}

/-- Translating the observation centre and observation cell translates the shell
environment. -/
theorem observationVector_shift (M : ABKModel d) (hR : IsRotationInvariant M)
    (n m : ℤ) (hm : n + 2 ≤ m) (t x y e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1)
    (hy : y ∈ cube x (m - 2)) (obs : Observation d n) (ω : ℤ → ShellField d) :
    observationVector M n e' obs (x + t) m (y + t) ω =
      observationVector M n e' obs x m y (ShellField.translateSequence t ω) := by
  have hzero : y - x ∈ cube (0 : Vec d) (m - 2) :=
    Prelim.mem_cube_iff_coord.2 fun i ↦ by
      simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero] using Prelim.mem_cube_iff_coord.1 hy i
  have hseq : ShellField.translateSequence (x + t) ω =
      ShellField.translateSequence x (ShellField.translateSequence t ω) := by
    funext k
    exact ShellField.ext fun z ↦ by
      simp only [ShellField.translateSequence_apply, ShellField.translate_apply, add_assoc]
  calc
    _ = observationVector M n e' obs 0 m (y - x) (ShellField.translateSequence (x + t) ω) :=
      (show y - x + (x + t) = y + t by abel) ▸
        observationVector_cube_translate M hR n m hm (x + t) (y - x) e' he' hzero obs ω
    _ = _ := by
      rw [hseq]
      have ht := observationVector_cube_translate M hR n m hm x (y - x) e' he' hzero obs
        (ShellField.translateSequence t ω)
      rw [show y - x + x = y by abel] at ht
      exact ht.symm

end AZCondensed.Slopes
