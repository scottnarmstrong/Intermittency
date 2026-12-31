module

public import SpontaneousStochasticity.Ergodic.StationaryMean
public import SpontaneousStochasticity.Frozen.Defs.ShellLaw
import Algsuperdiff.Section3.Cutoff.Symmetry

/-! # Lattice translations on the shell sequence space -/

public section

namespace SpontaneousStochasticity.Ergodic

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory

variable {d : ℕ}

theorem shellLattice_translate_zero (ω : ShellSequence d) :
    ShellField.translateSequence (latticeCast (0 : Fin d → ℤ)) ω = ω := by
  funext k
  apply ShellField.ext
  intro x
  have hz : latticeCast (0 : Fin d → ℤ) = (0 : Vec d) := by
    funext i
    exact Int.cast_zero
  rw [hz]
  simp only [ShellField.translateSequence_apply, ShellField.translate_apply, add_zero]

theorem shellLattice_translate_add (z y : Fin d → ℤ) (ω : ShellSequence d) :
    ShellField.translateSequence (latticeCast (z + y)) ω =
      ShellField.translateSequence (latticeCast z) (ShellField.translateSequence (latticeCast y) ω) := by
  funext k
  apply ShellField.ext
  intro x
  have hz : latticeCast (z + y) = latticeCast z + latticeCast y := by
    funext i
    exact Int.cast_add _ _
  rw [hz]
  simp only [ShellField.translateSequence_apply, ShellField.translate_apply, add_assoc]

/-- The standing shell law is invariant under every spatial translation. -/
theorem shellLaw_measurePreserving_translate {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P) (y : Vec d) :
    MeasurePreserving (ShellField.translateSequence y) P.toMeasure P.toMeasure := by
  obtain ⟨hPrefix, j1, j2, j3, j4, _⟩ := hP
  exact ⟨ShellField.measurable_translateSequence y,
    Algsuperdiff.Section3.Cutoff.sequenceLaw_stationary
      { nu := 1
        nu_pos := zero_lt_one
        gamma := gamma
        P := P
        shellPrefix := hPrefix
        J1 := j1
        J2 := j2
        J3 := j3
        J4 := j4 } y⟩

end SpontaneousStochasticity.Ergodic
