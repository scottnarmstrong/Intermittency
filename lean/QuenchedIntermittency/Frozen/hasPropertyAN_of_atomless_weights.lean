module

import QuenchedIntermittency.Provider.hasPropertyAN_of_atomless_weights
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import Mathlib.Probability.Independence.Conditional
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN

/-! # `hasPropertyAN_of_atomless_weights`

Source: *Quenched intermittency*, `sections/01-statements.tex:176-178, sections/01-statements.tex:181-183`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- Proposition 3.6(c) (`01-statements.tex:181`): if `𝐣_0 = ∑_{i ∈ I} W_i 𝐅_i` with `(𝐅_i)` a countable, locally
finite random family in `𝒥` (almost surely only finitely many `𝐅_i` do not vanish identically on a given bounded set)
and, conditionally on `(𝐅_i)`, the real `W_i` independent with atomless laws, the law has the property (AN). Realized
on a standard Borel probability space carrying `W`, `𝐅` and `j` of the law of `𝐣_0`. -/
theorem hasPropertyAN_of_atomless_weights (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 4)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M)
    (Ω' : Type) [MeasurableSpace Ω'] [StandardBorelSpace Ω'] (P' : Measure Ω')
    [IsProbabilityMeasure P'] (I : Type) [Countable I] (W : I → Ω' → ℝ)
    (F : I → Ω' → ShellField d) (j : Ω' → ShellField d) (hW : ∀ i, Measurable (W i))
    (hF : Measurable fun ω' i ↦ F i ω') (hj : Measurable j)
    (hlaw : P'.map j = M.P.toMeasure.map (fun ω ↦ ω 0))
    (hfin : ∀ᵐ ω' ∂P', ∀ R : ℝ, {i | ∃ x : Vec d, ‖x‖ ≤ R ∧ (F i ω').val.1 x ≠ 0}.Finite)
    (hsum : ∀ᵐ ω' ∂P', ∀ x : Vec d, (j ω').val.1 x = ∑' i, W i ω' • (F i ω').val.1 x)
    (hcond : iCondIndepFun (MeasurableSpace.comap (fun ω' i ↦ F i ω') inferInstance)
      hF.comap_le W P')
    (hatom : ∀ i, ∀ᵐ ω' ∂P', NullSingletonClass (condDistrib (W i) (fun ω' i ↦ F i ω') P' fun i ↦ F i ω')) :
    HasPropertyAN M :=
  by exact QuenchedIntermittency.Provider.hasPropertyAN_of_atomless_weights d hd cstar hcstar γ hγ M hM hrot Ω' P' I W F j hW hF hj hlaw hfin hsum hcond hatom

end

end QuenchedIntermittency
