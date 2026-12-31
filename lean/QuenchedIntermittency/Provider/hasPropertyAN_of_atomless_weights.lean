module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import Mathlib.Probability.Independence.Conditional
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
public import QuenchedIntermittency.Flat.AN.Atomless.Law

/-! Proof of the theorem `QuenchedIntermittency.hasPropertyAN_of_atomless_weights`
(`sections/01-statements.tex:176-178, 181-183`): the sum of the top `L` shells is handled by
induction on `L` (`qiatomless_topShellSum_null`). -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace QuenchedIntermittency.Provider

variable {d : ℕ}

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
    HasPropertyAN M := by
  have _ := And.intro (And.intro hd hcstar) (And.intro hγ hrot)
  exact fun L _ f hf hf0 => Flat.Atomless.qiatomless_topShellSum_null hM.1 P' W F j hW hF hj hlaw
    hfin hsum hcond hatom hf hf0 L

end QuenchedIntermittency.Provider
