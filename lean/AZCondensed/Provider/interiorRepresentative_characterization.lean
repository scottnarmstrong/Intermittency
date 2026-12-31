module

import AZCondensed.Model.Solution.InteriorRepresentative
public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue

/-! Proof of the theorem `interiorRepresentative_characterization`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported

namespace AZCondensed.Provider

/-- The shrinking-average limit is the unique interior continuous representative of the solution. -/
theorem interiorRepresentative_characterization {d : ℕ} (M : ABKModel d) (z : Vec d) (m : ℤ)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    let F := harmonicCubeFun M z m ω ξ
    ContinuousOn (shrinkingAverageLimit F) (cube z m) ∧
      shrinkingAverageLimit F =ᵐ[volume.restrict (cube z m)] F ∧
      ∀ v : Vec d → ℝ, ContinuousOn v (cube z m) → v =ᵐ[volume.restrict (cube z m)] F →
        Set.EqOn v (shrinkingAverageLimit F) (cube z m) :=
  by
    obtain ⟨hc, ha⟩ := harmonicCubeFun_continuousRepresentative M z m ω ξ
    refine ⟨hc, ha, fun v hv hvF x hx ↦ ?_⟩
    have hU := (Model.cube_isDomain z m).1
    obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp hU x hx
    have hb : euclideanBall x s ⊆ cube z m := fun y hy ↦ hsub (euclideanBall_subset_metricBall hs hy)
    exact (shrinkingAverageLimit_eq_of_local hs (hv.mono hb)
      (ae_restrict_of_ae_restrict_of_subset hb hvF)).symm

end AZCondensed.Provider
