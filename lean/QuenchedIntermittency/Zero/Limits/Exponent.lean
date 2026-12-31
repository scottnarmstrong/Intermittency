module

public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import QuenchedIntermittency.Frozen.Defs.inviscidExponent
public import QuenchedIntermittency.Frozen.Defs.dissipationExponent
import QuenchedIntermittency.Zero.Limits.Bridge

/-!
# `ξ_p`, `μ_q` as the real limits of *The intermittent field* (`06-zero.tex:18-26`)

*The intermittent field*'s theorems (`exists_inviscidExponent`, `quenched_exponents`) give the *real* limits of
`log₃ 𝒮⁰_p(N) / N`, `log₃ 𝒟_q(N) / N`; the exponents `inviscidExponent`, `dissipationExponent` of *Quenched
intermittency* are the `EReal` limits chosen from the `∃!` of `inviscidExponents_wellDefined`. They coincide
(`qizero_eq_of_logRate`).
-/

public section

open Filter Topology MeasureTheory Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace QuenchedIntermittency.Zero

variable {d : ℕ}

/-- `ξ_p` is the real limit of `log₃ 𝒮⁰_p(N) / N`. -/
theorem qizero_inviscidExponent_eq {M : ABKModel d} {p : ℝ} (hp : ∃! x : ℝ, IsInviscidExponent M p x)
    {e' : Vec d} (he : Book.Ch02.vecNorm e' = 1) {ξ0 : ℝ}
    (h : Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' p ((k : ℤ) + 2)
      (by omega)).toReal / ((k : ℝ) + 2)) atTop (𝓝 ξ0)) :
    inviscidExponent M p hp = ξ0 :=
  qizero_eq_of_logRate (Classical.choose_spec hp.exists e' he) h

/-- `μ_q` is the real limit of `log₃ 𝒟_q(N) / N`. -/
theorem qizero_dissipationExponent_eq {M : ABKModel d} {q : ℝ}
    (hq : ∃! x : ℝ, IsDissipationExponent M q x)
    {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)} (hμ : IsEnergyMeasure M 0 μ) {μ0 : ℝ}
    (h : Tendsto (fun k : ℕ ↦ Real.logb 3 (dissipationMoment M μ q ((k : ℤ) + 2)
      (by omega)).toReal / ((k : ℝ) + 2)) atTop (𝓝 μ0)) :
    dissipationExponent M q hq = μ0 :=
  qizero_eq_of_logRate (Classical.choose_spec hq.exists μ hμ) h

end QuenchedIntermittency.Zero
