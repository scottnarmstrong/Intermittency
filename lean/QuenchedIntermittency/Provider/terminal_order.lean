module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import Mathlib.Analysis.Convex.Function
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import QuenchedIntermittency.Frozen.Defs.HasGaussianComponent
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
public import QuenchedIntermittency.Frozen.Defs.IsCentredGaussianProcess
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import QuenchedIntermittency.Frozen.Defs.IsShellLaw
public import QuenchedIntermittency.Frozen.Defs.Separation_qicm_shellCoord
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate
public import QuenchedIntermittency.Frozen.Defs.roughestExponent
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import QuenchedIntermittency.Frozen.Defs.terminalCoeff
public import QuenchedIntermittency.Frozen.Defs.upperLogRate
public import QuenchedIntermittency.Order.isModelZeroShellLaw_of_isShellLaw
import QuenchedIntermittency.Ext.UpdB.OrderLimits.BelowCritical
import QuenchedIntermittency.Ext.UpdB.OrderLowerFinal.Main
import QuenchedIntermittency.Ext.UpdB.OrderTerminal.Main

/-! # Proof of `terminal_order`

Source: *Quenched intermittency*, `sections/01-statements.tex:384-389`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency.Separation
open scoped ENNReal NNReal

namespace QuenchedIntermittency.Provider

noncomputable section

/-- Corollary 3.20 (`01-statements.tex:384–389`).
(a) For a law of the shell and `ε ∈ (0, 1/2)`, the threshold `γ_ε` can be chosen such that, with
`θ = Υ′(Λ_c)√γ`, besides the conclusions of Theorem 3.19(b) at this same threshold, almost
surely, for every slope as in Theorem 3.19(b): the terminal order
`r_term(ξ) = inf {r ≥ 2 : A^−(r) > r(1 − s(ξ))}` lies in `[(1−ε)Λ_tγ^{−1/2}, (1+ε)Λ_tγ^{−1/2}]`,
`1 − s(ξ) ∈ [(1−ε)θ, (1+ε)θ]` and `d + γ − inf_{A_*} dim_loc(μ_ξ, ·) ∈ [2(1−ε)θ, 2(1+ε)θ]`.
(b) For a model zero-shell law `ρ` with centred Gaussian `𝐣₀`: `Υ(λ) = λ²/(2(d+2))`,
`Λ_c = (2d(d+2))^{1/2}`, `Λ_t = 2Λ_c`, `Υ′(Λ_c) = (2d/(d+2))^{1/2}`; and for `ε ∈ (0, 1/2)` there is
`γ_G > 0`, depending only on the data and `ε`, chosen before the law, such that for `γ ≤ γ_G` and
every law at `γ` with centred Gaussian shell `𝐣₀` the conclusions of Theorem 3.19(b) and of (a)
hold (with the Gaussian values), on a single event for all unit `ξ`. -/
theorem terminal_order (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    (∀ (ρ : ProbabilityMeasure (ShellField d)) (hρ : IsShellLaw cstar ρ),
      have hρ₀ := isModelZeroShellLaw_of_isShellLaw hcstar hρ
      ∃ (Λc Λt : ℝ) (hc : criticalCoeff cstar ρ hρ₀ = (Λc : EReal)),
      terminalCoeff cstar ρ hρ₀ ⟨Λc, hc⟩ = (Λt : EReal) ∧ 0 < Λc ∧ Λc < Λt ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ γε : ℝ, 0 < γε ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γε →
            let pm : ℝ := (1 - ε) * Λc * γ ^ (-(1 / 2 : ℝ))
            let pp : ℝ := (1 + ε) * Λc * γ ^ (-(1 / 2 : ℝ))
            let θ : ℝ := deriv (strainProfile cstar ρ hρ₀) Λc * Real.sqrt γ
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
            ∀ᵐ ω ∂M.P.toMeasure, ∀ (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1),
              (0 < vecDot ξ (matVecMul (μ ω (cube 0 (-2))) ξ) ∨ HasPropertyAN M ∨
                ∃ cG : ℝ, 0 < cG ∧ HasGaussianComponent M γ cG) →
              ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
              let Qp : ℝ → EReal := fun p ↦ upperLogRate (fun k ↦
                ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω))
              let Qm : ℝ → EReal := fun p ↦ lowerLogRate (fun k ↦
                ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω))
              let Am : ℝ → EReal := fun p ↦ lowerLogRate (fun k ↦
                inviscidStructureFn M e' p ((k : ℤ) + 2) (by omega))
              let s : EReal := roughestExponent ξ hξ ω
              let dmin : EReal :=
                ⨅ x ∈ cube (0 : Vec d) (-2), MatrixChaos.lowerLocalDim (slopeEnergyMeasure ξ (μ ω)) x
              (∀ p : ℝ, 2 ≤ p → p ≤ pm → Qm p = ((ξf p : ℝ) : EReal) ∧ Qp p = ((ξf p : ℝ) : EReal)) ∧
              (∀ p : ℝ, pp < p → Qp p < Am p) ∧
              sInf {r : ℝ | 2 ≤ r ∧ Qp r < Am r} ∈ Set.Icc pm pp ∧
              sInf {r : ℝ | 2 ≤ r ∧ (r : EReal) * (1 - s) < Am r} ∈
                Set.Icc ((1 - ε) * Λt * γ ^ (-(1 / 2 : ℝ))) ((1 + ε) * Λt * γ ^ (-(1 / 2 : ℝ))) ∧
              (((1 - ε) * θ : ℝ) : EReal) ≤ 1 - s ∧ 1 - s ≤ (((1 + ε) * θ : ℝ) : EReal) ∧
              ((2 * (1 - ε) * θ : ℝ) : EReal) ≤ (((d : ℝ) + γ : ℝ) : EReal) - dmin ∧
              (((d : ℝ) + γ : ℝ) : EReal) - dmin ≤ ((2 * (1 + ε) * θ : ℝ) : EReal)) ∧
    (∀ ρ : ProbabilityMeasure (ShellField d), ∀ hρ : IsModelZeroShellLaw cstar ρ,
      IsCentredGaussianProcess qicm_shellCoord ρ.toMeasure →
      let Λc : ℝ := Real.sqrt (2 * d * (d + 2))
      ∃ hc : criticalCoeff cstar ρ hρ = (Λc : EReal),
        (∀ t : ℝ, strainProfile cstar ρ hρ t = t ^ 2 / (2 * (d + 2))) ∧
        terminalCoeff cstar ρ hρ ⟨Λc, hc⟩ = ((2 * Λc : ℝ) : EReal) ∧
        deriv (strainProfile cstar ρ hρ) Λc = Real.sqrt (2 * d / (d + 2))) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ γG : ℝ, 0 < γG ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γG →
      let Λc : ℝ := Real.sqrt (2 * d * (d + 2))
      let pm : ℝ := (1 - ε) * Λc * γ ^ (-(1 / 2 : ℝ))
      let pp : ℝ := (1 + ε) * Λc * γ ^ (-(1 / 2 : ℝ))
      let θ : ℝ := Real.sqrt (2 * d / (d + 2)) * Real.sqrt γ
      2 < pm ∧ pm < pp ∧ pp < γ ^ (-(3 / 4 : ℝ)) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        IsCentredGaussianProcess qicm_shellCoord (ShellField.zeroShellLaw M.P).toMeasure →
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
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1),
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        let Qp : ℝ → EReal := fun p ↦ upperLogRate (fun k ↦
          ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω))
        let Qm : ℝ → EReal := fun p ↦ lowerLogRate (fun k ↦
          ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω))
        let Am : ℝ → EReal := fun p ↦ lowerLogRate (fun k ↦
          inviscidStructureFn M e' p ((k : ℤ) + 2) (by omega))
        let s : EReal := roughestExponent ξ hξ ω
        let dmin : EReal :=
          ⨅ x ∈ cube (0 : Vec d) (-2), MatrixChaos.lowerLocalDim (slopeEnergyMeasure ξ (μ ω)) x
        (∀ p : ℝ, 2 ≤ p → p ≤ pm → Qm p = ((ξf p : ℝ) : EReal) ∧ Qp p = ((ξf p : ℝ) : EReal)) ∧
        (∀ p : ℝ, pp < p → Qp p < Am p) ∧
        sInf {r : ℝ | 2 ≤ r ∧ Qp r < Am r} ∈ Set.Icc pm pp ∧
        sInf {r : ℝ | 2 ≤ r ∧ (r : EReal) * (1 - s) < Am r} ∈
          Set.Icc ((1 - ε) * (2 * Λc) * γ ^ (-(1 / 2 : ℝ)))
            ((1 + ε) * (2 * Λc) * γ ^ (-(1 / 2 : ℝ))) ∧
        (((1 - ε) * θ : ℝ) : EReal) ≤ 1 - s ∧ 1 - s ≤ (((1 + ε) * θ : ℝ) : EReal) ∧
        ((2 * (1 - ε) * θ : ℝ) : EReal) ≤ (((d : ℝ) + γ : ℝ) : EReal) - dmin ∧
        (((d : ℝ) + γ : ℝ) : EReal) - dmin ≤ ((2 * (1 + ε) * θ : ℝ) : EReal)) :=
  terminal_order_of_steps d hd cstar hcstar (structureFn_lower_profile d hd cstar hcstar)
    (spatialAvg_coincide_below_critical d hd cstar hcstar)

end

end QuenchedIntermittency.Provider
