module

public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.structureFunction
import AZCondensed.Local.Localized.ObservationMoment
import AZCondensed.Model.Obs.Identity
import AZCondensed.Model.Meas.Observation

/-! # The common moment for both observations -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise

namespace AZCondensed.Induction

/-- At admissible lattice centres the observation moment is stationary, by the
cell identity and the stationarity of the shell law. -/
theorem observationMoment_eq_at_lattice_center {d : ℕ} (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    (n m : ℤ) (hm : n + 2 ≤ m) (p : ℝ) (hp : 2 ≤ p)
    (hr : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ))
    (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1) (obs : Observation d n) (z : Fin d → ℤ) :
    observationMoment M n e' obs p m z = observationMoment M n e' obs p m 0 ∧
    (∀ e : Vec d, Book.Ch02.vecNorm e = 1 →
      observationMoment M n e' none p m z = structureFunction M n e e' p m) := by
  refine observationMoment_eq_of_inputs (fun {D} N _ _ _ hN n' m' z' e v hm' he hv q hq ↦ ?_)
    d γ cstar M hM hR n m hm p hp hr e' he' obs z
  let x : Vec D := (3 : ℝ) ^ (m' - 2) • fun i ↦ (z' i : ℝ)
  refine Model.cell_observation_moment_eq_of_inputs N ?_ n' m' x e v q hN hm' ⟨z', rfl⟩ he hv hq
  intro n'' m'' z'' y e'' ξ h hz hy hyz o hu ω
  refine Model.observationVector_dot N n'' m'' h z'' y e'' hz hy hyz o (fun ho ↦ ?_) ω ξ
  rw [← Book.Ch02.vecNorm_sq_eq_vecNormSq, hu ho, one_pow]

end AZCondensed.Induction
