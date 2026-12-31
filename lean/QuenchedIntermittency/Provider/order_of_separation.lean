module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import Mathlib.Analysis.Convex.Function
public import QuenchedIntermittency.Frozen.Defs.HasGaussianComponent
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import QuenchedIntermittency.Frozen.Defs.IsShellLaw
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate
public import QuenchedIntermittency.Frozen.Defs.terminalCoeff
public import QuenchedIntermittency.Frozen.Defs.upperLogRate
public import QuenchedIntermittency.Order.isModelZeroShellLaw_of_isShellLaw
import QuenchedIntermittency.Ext.UpdB.OrderLimits.BelowCritical
import QuenchedIntermittency.Ext.UpdB.OrderLowerFinal.Main
import QuenchedIntermittency.Ext.UpdB.OrderSeparation.Main

/-! # Proof of `order_of_separation`

Source: *Quenched intermittency*, `sections/01-statements.tex:368-378`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency.Provider

noncomputable section

/-- Theorem 3.19 (`01-statements.tex:368–378`). Fix a law of the shell `ρ`.
(a) `Λ_c`, `Λ_t` are reals with `0 < Λ_c < Λ_t`.
(b) For `ε ∈ (0, 1/2)` there is `γ_ε > 0` (depending on the data, the law and `ε`) such that for
`γ ≤ γ_ε`, with `p_± = (1 ± ε)Λ_c γ^{−1/2}`: `2 < p_− < p_+ < γ^{−3/4}`; for every law at `γ` with
shell-zero law `ρ`, the cell moments are integrable, the exponent `ξ_p` exists for every real
`p ∈ [2, γ^{−3/4}]` and is convex there, an energy measure exists, and almost surely, for every
slope as in (b) and every unit `e′`: `Q^−(p;ξ) = Q^+(p;ξ) = ξ_p` for `p ∈ [2, p_−]`,
`Q^+(p;ξ) < A^−(p)` for `p > p_+`, and `r_sep(ξ) = inf {r ≥ 2 : A^−(r) > Q^+(r;ξ)} ∈ [p_−, p_+]`.
(c) For `λ > 0` and `η > 0` there is `γ′ > 0` such that for `γ ≤ γ′`, `λγ^{−1/2} ∈ [2, γ^{−3/4}]`
(the range of (b)), and for every law at `γ` with shell-zero law `ρ` the exponent at the order
`λγ^{−1/2}` exists and is within `η` of `Υ(λ)`. -/
theorem order_of_separation (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ (ρ : ProbabilityMeasure (ShellField d)) (hρ : IsShellLaw cstar ρ),
    have hρ₀ := isModelZeroShellLaw_of_isShellLaw hcstar hρ
    ∃ (Λc Λt : ℝ) (hc : criticalCoeff cstar ρ hρ₀ = (Λc : EReal)),
      terminalCoeff cstar ρ hρ₀ ⟨Λc, hc⟩ = (Λt : EReal) ∧ 0 < Λc ∧ Λc < Λt ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ γε : ℝ, 0 < γε ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γε →
      let pm : ℝ := (1 - ε) * Λc * γ ^ (-(1 / 2 : ℝ))
      let pp : ℝ := (1 + ε) * Λc * γ ^ (-(1 / 2 : ℝ))
      2 < pm ∧ pm < pp ∧ pp < γ ^ (-(3 / 4 : ℝ)) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ShellField.zeroShellLaw M.P = ρ →
      (∀ (p : ℝ), 2 ≤ p → ∀ (N : ℤ), 2 ≤ N →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p) M.P.toMeasure) ∧
      ∃ ξf : ℝ → ℝ, ConvexOn ℝ (Set.Icc 2 (γ ^ (-(3 / 4 : ℝ)))) ξf ∧
        (∀ p ∈ Set.Icc (2 : ℝ) (γ ^ (-(3 / 4 : ℝ))), ∀ x : ℝ,
          IsInviscidExponent M p x ↔ x = ξf p) ∧
      (∃ μ, IsEnergyMeasure M 0 μ) ∧
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
        (0 < vecDot ξ (matVecMul (μ ω (cube 0 (-2))) ξ) ∨ HasPropertyAN M ∨
          ∃ cG : ℝ, 0 < cG ∧ HasGaussianComponent M γ cG) →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        let Qp : ℝ → EReal := fun p ↦ upperLogRate (fun k ↦
          ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω))
        let Qm : ℝ → EReal := fun p ↦ lowerLogRate (fun k ↦
          ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω))
        let Am : ℝ → EReal := fun p ↦ lowerLogRate (fun k ↦
          inviscidStructureFn M e' p ((k : ℤ) + 2) (by omega))
        (∀ p : ℝ, 2 ≤ p → p ≤ pm → Qm p = ((ξf p : ℝ) : EReal) ∧ Qp p = ((ξf p : ℝ) : EReal)) ∧
        (∀ p : ℝ, pp < p → Qp p < Am p) ∧
        sInf {r : ℝ | 2 ≤ r ∧ Qp r < Am r} ∈ Set.Icc pm pp) ∧
      (∀ t : ℝ, 0 < t → ∀ η : ℝ, 0 < η → ∃ γ' : ℝ, 0 < γ' ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ' →
      t * γ ^ (-(1 / 2 : ℝ)) ∈ Set.Icc (2 : ℝ) (γ ^ (-(3 / 4 : ℝ))) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ShellField.zeroShellLaw M.P = ρ →
        (∀ (p : ℝ), 2 ≤ p → ∀ (N : ℤ), 2 ≤ N →
          ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
            Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
              Book.Ch02.vecNorm (matVecMul (matTranspose
                (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p) M.P.toMeasure) ∧
        (∃ x : ℝ, IsInviscidExponent M (t * γ ^ (-(1 / 2 : ℝ))) x) ∧
        ∀ x : ℝ, IsInviscidExponent M (t * γ ^ (-(1 / 2 : ℝ))) x →
          |x - strainProfile cstar ρ hρ₀ t| ≤ η) :=
  order_of_separation_of_steps d hd cstar hcstar (structureFn_lower_profile d hd cstar hcstar)
    (spatialAvg_coincide_below_critical d hd cstar hcstar)

end

end QuenchedIntermittency.Provider
