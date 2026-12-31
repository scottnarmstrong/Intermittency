module

public import SpontaneousStochasticity.Frozen.Defs.IsViscousPathFamily
public import MarkovProcess.Feller.Semigroup
import SpontaneousStochasticity.Viscous.Exist.Euclidean
import SpontaneousStochasticity.Viscous.Kernel.Identification
import SpontaneousStochasticity.Viscous.Markov.Restart

/-! # The canonical viscous law at each sample and viscosity -/

public section

namespace SpontaneousStochasticity.Viscous

open Homogenization MarkovProcess

variable {d : ℕ} {gamma : ℝ} (hd : 2 ≤ d)
  (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
  (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v})

/-- The descended Euclidean law obtained from the positive-viscosity Feller kernels. -/
noncomputable def livePathLawFor : Vec d → PathLaw d :=
  have : NeZero d := ⟨by omega⟩
  livePathLaw (viscousOnePointRegular hgamma j nu hd)

theorem livePathLawFor_isViscousPathFamily :
    IsViscousPathFamily hgamma j nu (livePathLawFor hd hgamma j nu) := by
  have : NeZero d := ⟨by omega⟩
  unfold livePathLawFor
  exact livePathLaw_isViscousPathFamily hgamma j nu hd

theorem livePathLawFor_exists_feller :
    ∃ K : SubMarkovKernelSemigroup (Vec d),
      IsStrongMarkovPathFamily (livePathLawFor hd hgamma j nu) K ∧ K.IsFellerKernelSemigroup := by
  have : NeZero d := ⟨by omega⟩
  refine ⟨(viscousC0BarrierData hgamma j nu hd).resolvent.kernelSemigroup, ?_, ?_⟩
  · unfold livePathLawFor
    exact livePathLaw_isStrongMarkov (viscousOnePointRegular hgamma j nu hd)
      (viscous_kernel_identification hgamma j nu hd).1
  · exact viscous_kernel_is_feller hgamma j nu hd

end SpontaneousStochasticity.Viscous
