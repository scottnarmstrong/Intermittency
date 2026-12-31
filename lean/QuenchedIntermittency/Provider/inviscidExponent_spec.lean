module

public import QuenchedIntermittency.Frozen.Defs.inviscidExponent

/-! Proof of the theorem `QuenchedIntermittency.inviscidExponent_spec` (`sections/01-statements.tex:87-91`). -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency.Provider

variable {d : ℕ}

theorem inviscidExponent_spec {M : ABKModel d} {p : ℝ} (hp : ∃! x : ℝ, IsInviscidExponent M p x) :
    IsInviscidExponent M p (inviscidExponent M p hp) ∧
      ∀ y : ℝ, IsInviscidExponent M p y → y = inviscidExponent M p hp :=
  ⟨Classical.choose_spec hp.exists, fun _ hy ↦ hp.unique hy (Classical.choose_spec hp.exists)⟩

end QuenchedIntermittency.Provider
