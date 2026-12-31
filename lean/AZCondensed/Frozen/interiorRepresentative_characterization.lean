module

import AZCondensed.Provider.interiorRepresentative_characterization
import AZCondensed.Model.Solution.InteriorRepresentative
public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue

/-! # `interiorRepresentative_characterization` (Section 3.5 and the proof of Lemma 3.5)

Canonical representative characterization for all harmonic cube responses. -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported

namespace AZCondensed

/-- The shrinking-average limit is the unique interior continuous representative of the solution. -/
theorem interiorRepresentative_characterization {d : ℕ} (M : ABKModel d) (z : Vec d) (m : ℤ)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    let F := harmonicCubeFun M z m ω ξ
    ContinuousOn (shrinkingAverageLimit F) (cube z m) ∧
      shrinkingAverageLimit F =ᵐ[volume.restrict (cube z m)] F ∧
      ∀ v : Vec d → ℝ, ContinuousOn v (cube z m) → v =ᵐ[volume.restrict (cube z m)] F →
        Set.EqOn v (shrinkingAverageLimit F) (cube z m) :=
  by exact AZCondensed.Provider.interiorRepresentative_characterization M z m ω ξ

end AZCondensed
