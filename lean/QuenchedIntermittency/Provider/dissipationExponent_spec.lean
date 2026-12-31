module

public import QuenchedIntermittency.Frozen.Defs.dissipationExponent

/-! Proof of the theorem `QuenchedIntermittency.dissipationExponent_spec` (`sections/01-statements.tex:87-91`). -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency.Provider

variable {d : ℕ}

theorem dissipationExponent_spec {M : ABKModel d} {q : ℝ}
    (hq : ∃! x : ℝ, IsDissipationExponent M q x) :
    IsDissipationExponent M q (dissipationExponent M q hq) ∧
      ∀ y : ℝ, IsDissipationExponent M q y → y = dissipationExponent M q hq :=
  ⟨Classical.choose_spec hq.exists, fun _ hy ↦ hq.unique hy (Classical.choose_spec hq.exists)⟩

end QuenchedIntermittency.Provider
