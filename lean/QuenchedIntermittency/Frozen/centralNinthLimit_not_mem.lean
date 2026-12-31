module

import QuenchedIntermittency.Provider.centralNinthLimit_not_mem
public import QuenchedIntermittency.Frozen.Defs.centralNinthLimit
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN

/-! # `centralNinthLimit_not_mem`

Source: *Quenched intermittency*, `sections/01-statements.tex:193, sections/07-flat.tex:107`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Set Topology TopologicalSpace Matrix
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- Theorem 3.7, last sentence: on a single full-measure event, all unit directions fail the endpoint negative-Sobolev
regularity. The rank-one matrix readout is (T ξ) ξᵀ. -/
theorem centralNinthLimit_not_mem (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → HasPropertyAN M →
      ∃ h : ∃! G : Germ (ae M.P.toMeasure) (CnTest d → ℝ),
        ∃ T, IsCentralNinthLimit M γ T ∧ (T : Germ (ae M.P.toMeasure) (CnTest d → ℝ)) = G,
      Germ.LiftPred (fun T : CnTest d → ℝ ↦ ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
        MatrixChaos.sobolevNegNorm (γ / 2)
          (fun Φ ↦ T (fun i j ↦ ξ j • ∑ k, ξ k • Φ i k)) = ⊤) (centralNinthLimit M γ h) :=
  by exact QuenchedIntermittency.Provider.centralNinthLimit_not_mem d hd cstar hcstar

end

end QuenchedIntermittency
