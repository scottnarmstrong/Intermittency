module

public import QuenchedIntermittency.Frozen.Defs.IsCentralNinthLimit

import QuenchedIntermittency.NinthLimit.Main

/-! Proof of `QuenchedIntermittency.centralNinthLimit_wellDefined`. -/

public section

open MeasureTheory Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency.Provider

/-- Existence and uniqueness of the simultaneous central-ninth limit as an a.e. class. -/
theorem centralNinthLimit_wellDefined (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃! G : Germ (ae M.P.toMeasure) (CnTest d → ℝ),
        ∃ T, IsCentralNinthLimit M γ T ∧ (T : Germ (ae M.P.toMeasure) (CnTest d → ℝ)) = G := by
  exact qininthW_wellDefined d hd cstar hcstar

end QuenchedIntermittency.Provider
