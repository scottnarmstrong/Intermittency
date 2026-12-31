module

public import SpontaneousStochasticity.Frozen.Defs.IsViscousPathFamily
import SpontaneousStochasticity.Viscous.Exist.Euclidean
import SpontaneousStochasticity.Viscous.Tests.Uniqueness

/-! # Proof of `SpontaneousStochasticity.existsUniqueViscousPathFamily`

Existence and uniqueness of the positive-viscosity path family. -/

public section

namespace SpontaneousStochasticity.Provider

open Homogenization
open SpontaneousStochasticity.Viscous

/-- The descended law exists at every start and is the unique family satisfying
the Markov and killed Dirichlet characterization. -/
theorem existsUniqueViscousPathFamily {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) :
    ∃! L : Vec d → PathLaw d, IsViscousPathFamily hgamma j nu L := by
  let : NeZero d := ⟨by omega⟩
  let h := livePathLaw_isViscousPathFamily hgamma j nu hd
  exact ⟨_, h, fun _ hL ↦ isViscousPathFamily_unique hd hL h⟩

end SpontaneousStochasticity.Provider
