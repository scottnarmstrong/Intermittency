module

import ScalarMultifractal.Provider.existsUnique_forcedScalarSetting
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import ScalarMultifractal.Frozen.Defs.IsForcedScalarSetting

/-! # `existsUnique_forcedScalarSetting`

Source: *The multifractal structure*, `sections/14-forced.tex:9-57`.

The objects of Theorem 3.21 exist and are unique. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency LagrangianIntermittency
open SpontaneousStochasticity
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

/-- The objects of Theorem 3.21 exist and are unique (from `14-forced.tex:9-15` and parts of Lemma 13.1(a)-(c),
`14-forced.tex:34-57`): for `γ ≤ γ₀`, every law, `λ > 0` and real `f ∈ C₀(ℝ^d) ∩ L²(ℝ^d)` there is a setting; two
settings have almost surely the same `θ`, the same `θ^ν` and `∇θ^ν` as classes, and the same `μθ`; almost surely
`|θ| ≤ λ⁻¹ sup|f|` and `μθ(ℝ^d) ≤ λ⁻¹ ‖f‖₂²`; and the test variables are measurable for the completed law. -/
theorem existsUnique_forcedScalarSetting (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ0 : ℝ, ∃ hγ032 : γ0 ≤ 1 / 32, 0 < γ0 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ) (hγ0 : γ ≤ γ0),
      have hγ' : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hγ, hγ0.trans hγ032⟩
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ lam : ℝ, 0 < lam → ∀ f : Vec d → ℝ, Continuous f →
        Tendsto f (cocompact (Vec d)) (𝓝 0) → ∀ hf : MemLp f 2 volume,
      (∃ θ u g μθ, IsForcedScalarSetting hd hγ' M lam f hf θ u g μθ) ∧
      ∀ θ u g μθ, IsForcedScalarSetting hd hγ' M lam f hf θ u g μθ →
        (∀ θ' u' g' μθ', IsForcedScalarSetting hd hγ' M lam f hf θ' u' g' μθ' →
          ∀ᵐ ω ∂M.P.toMeasure, θ' ω = θ ω ∧ μθ' ω = μθ ω ∧
            ∀ ν : ℝ, 0 < ν → u' ν ω =ᵐ[volume] u ν ω ∧ g' ν ω =ᵐ[volume] g ν ω) ∧
        (∀ᵐ ω ∂M.P.toMeasure, (∀ x, |θ ω x| ≤ lam⁻¹ * ⨆ y, |f y|) ∧
          μθ ω Set.univ ≤ ENNReal.ofReal (lam⁻¹ * ∫ x, f x ^ 2)) ∧
        ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
          AEMeasurable (fun ω ↦ ∫ x, χ x ∂μθ ω) M.P.toMeasure ∧
          ∀ ν : ℝ, 0 < ν →
            AEMeasurable (fun ω ↦ ∫ x, χ x * (ν * ∑ i, g ν ω x i ^ 2)) M.P.toMeasure :=
  by exact ScalarMultifractal.Provider.existsUnique_forcedScalarSetting d hd cstar hcstar

end

end ScalarMultifractal
