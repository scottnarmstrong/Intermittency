module

public import QuenchedIntermittency.Frozen.Defs.centralNinthLimit
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN

import QuenchedIntermittency.NinthLimit.Main

/-! Proof of `QuenchedIntermittency.centralNinthLimit_not_mem`. -/

public section

open MeasureTheory Filter Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency.Provider

/-- Theorem 3.7, last sentence: on a single full-measure event, all unit directions fail the
endpoint negative-Sobolev regularity. The rank-one matrix readout is (T ξ) ξᵀ. -/
theorem centralNinthLimit_not_mem (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → HasPropertyAN M →
      ∃ h : ∃! G : Germ (ae M.P.toMeasure) (CnTest d → ℝ),
        ∃ T, IsCentralNinthLimit M γ T ∧ (T : Germ (ae M.P.toMeasure) (CnTest d → ℝ)) = G,
      Germ.LiftPred (fun T : CnTest d → ℝ ↦ ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
        MatrixChaos.sobolevNegNorm (γ / 2)
          (fun Φ ↦ T (fun i j ↦ ξ j • ∑ k, ξ k • Φ i k)) = ⊤) (centralNinthLimit M γ h) := by
  exact qininthW_not_mem d hd cstar hcstar

end QuenchedIntermittency.Provider
