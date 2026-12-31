module

public import SpontaneousStochasticity.Interfaces.Gridselect
import SpontaneousStochasticity.KBridge.Occupation

/-! # Evaluation of the closed-cube limit along positive viscosities -/

public section

namespace SpontaneousStochasticity.Occupation

open Filter Homogenization Interfaces.Gridselect MeasureTheory Resolvent Set Viscous
open scoped Topology

/-- The uniform limit of the Sobolev representatives also gives the limit at each
start for the continuous viscous representatives of a bounded continuous test. -/
theorem occupation_viscous_tendsto_zeroKilled {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (lam : Ioi (0 : ℝ))
    (f : C(Vec d, ℝ)) (hf : Measurable f) {D : ℝ} (hD : ∀ x, |f x| ≤ D)
    (u : C(Vec d, ℝ)) (hu : isZeroKilledResolvent hd hg j z hr lam (restrictCubeContinuous z r f) u)
    {x : Vec d} (hx : x ∈ closure (openCube z r)) :
    Tendsto (fun nu : Ioi (0 : ℝ) => viscousCubeRep hg j nu hd z hr lam.1 lam.2.le f hf hD x)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (u x)) := by
  let Q := openCube z r
  let x' : closure Q := ⟨x, hx⟩
  obtain ⟨_, load, hload, hlim, _⟩ := hu
  have hfload : (load.1 : Vec d → ℝ) =ᵐ[volume.restrict Q] f := by
    refine hload.trans ((ae_restrict_mem (μ := volume) (viscousCube_domain z r).isOpen.measurableSet).mono ?_)
    intro y hy
    rw [extendCubeDatum_apply, dite_eq_left hy]
    rfl
  have hlim' := ((continuous_eval_const x').tendsto _).comp hlim
  refine hlim'.congr (fun nu => ?_)
  exact (KBridge.viscousCubeRep_eq_killedResolventRep hd hg j nu z hr lam.2.le
    f hf hD load.1 hfload load.2 x').symm

end SpontaneousStochasticity.Occupation
