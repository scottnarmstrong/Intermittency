module

public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.structureFunction
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.topObservationW
public import AZCondensed.Frozen.Defs.tripleAverage
public import Algsuperdiff.Section4.Support.Events
import AZCondensed.TwoLevel.StartupB.Grid
import AZCondensed.Prelim.Grid.Partition

/-! # Normalized observation moments on the nested grids -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AZCondensed.TwoLevel

/-- Section 8.1.
The innermost average is the moment at the lower scale, and the moment at
the top scale is the nested average of the transported vector plus the pair difference. -/
theorem top_and_fine_observation_moments_of_inputs
    (e_obs_moment : ∀ (d : ℕ) (γ cstar : ℝ) (M : ABKModel d)
      (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
      (n m : ℤ) (_hm : n + 2 ≤ m) (p : ℝ) (_hp : 2 ≤ p)
      (_hp' : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ))
      (e' : Vec d) (_he' : Book.Ch02.vecNorm e' = 1)
      (obs : Observation d n) (z : Fin d → ℤ),
      observationMoment M n e' obs p m z = observationMoment M n e' obs p m 0 ∧
      (∀ e : Vec d, Book.Ch02.vecNorm e = 1 →
        observationMoment M n e' none p m z = structureFunction M n e e' p m))
    {d : ℕ} (γ cstar : ℝ) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    (n m L c : ℤ) (hn : n + 2 ≤ c) (hc : c ≤ L) (hL : L ≤ m) (p : ℝ) (hp : 2 ≤ p)
    (hp' : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ))
    (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1) (obs : Observation d n) (b : Fin d → ℤ) :
    let z' := triadicLatticePoint (c - 2) b
    (∫⁻ ω, ENNReal.ofReal (latticeAverage z' n (c - 2) fun y ↦
      Book.Ch02.vecNorm (observationVector M n e' obs z' c y ω) ^ p) ∂M.P.toMeasure) =
        observationMoment M n e' obs p c 0 ∧
    observationMoment M n e' obs p m 0 = ∫⁻ ω, ENNReal.ofReal (tripleAverage n m L c fun z _ y ↦
      let w := topObservationW M n e' obs m L z y ω
      let β := observationVector M n e' obs 0 m y ω - w
      Book.Ch02.vecNorm (w + β) ^ p) ∂M.P.toMeasure := by
  intro z'
  refine ⟨(e_obs_moment d γ cstar M hM hR n c hn p hp hp' e' he' obs b).1, ?_⟩
  unfold observationMoment tripleAverage
  have hzero : (3 : ℝ) ^ (m - 2) • (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) =
      (0 : Vec d) := by
    funext i
    simp
  simp only [hzero, add_sub_cancel]
  simp_rw [latticeAverage_nested (show n ≤ c - 2 by omega) (show c - 2 ≤ L - 2 by omega)]
  apply lintegral_congr
  intro ω
  congr 1
  exact (latticeAverage_nested (show n ≤ L - 2 by omega) (show L - 2 ≤ m - 2 by omega) 0
    (fun y ↦ Book.Ch02.vecNorm (observationVector M n e' obs 0 m y ω) ^ p)).symm

end AZCondensed.TwoLevel
