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
public import QuenchedIntermittency.Ext.UpdB.OrderSeparation.Inputs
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
import QuenchedIntermittency.Ext.UpdB.OrderSeparation.Law
import QuenchedIntermittency.Ext.UpdB.OrderSeparation.Profile
import QuenchedIntermittency.Ext.UpdB.OrderSeparation.Threshold
import QuenchedIntermittency.Ext.UpdB.OrderSeparation.Uniform
import QuenchedIntermittency.Ext.UpdB.OrderTerminal.Clauses
import QuenchedIntermittency.Ext.UpdB.OrderTerminal.Gaussian
import QuenchedIntermittency.Ext.UpdB.Rescale.ShellLaw
import QuenchedIntermittency.Frozen.hasPropertyAN_of_gaussian

/-! # Corollary 3.20 from Steps 6 and 8(b)

`sections/12-order.tex:556-592` (proof of Corollary 3.20) and `sections/01-statements.tex:384-389`.
The two hypotheses are the statements of Step 6 and Step 8(b).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency.Separation
open scoped ENNReal NNReal

namespace QuenchedIntermittency

/-- Theorem 3.19(b) and Corollary 3.20(a) in the uniform form: for a profile function `Υ` and
`ε ∈ (0, 1/2)` one threshold `γ_ε` serves every law of the shell with `strainProfile = Υ`, and all
conclusions hold for the same exponent function on one event. The hypotheses are the statements of
Steps 6 and 8(b). -/
theorem terminal_order_uniform_of_steps (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hlow : LowerProfileInput d hd cstar hcstar)
    (hcrit : BelowCriticalInput d hd cstar hcstar) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ (Υ : ℝ → ℝ) (ε : ℝ), 0 < ε → ε < 1 / 2 → ∃ γε : ℝ, 0 < γε ∧
    ∀ (ρ : ProbabilityMeasure (ShellField d)) (hρ : IsShellLaw cstar ρ),
      have hρ₀ := isModelZeroShellLaw_of_isShellLaw hcstar hρ
      strainProfile cstar ρ hρ₀ = Υ → ∀ (Λc Λt : ℝ) (hc : criticalCoeff cstar ρ hρ₀ = (Λc : EReal)),
      terminalCoeff cstar ρ hρ₀ ⟨Λc, hc⟩ = (Λt : EReal) →
      ∀ γ : ℝ, 0 < γ → γ ≤ γε →
      let pm : ℝ := (1 - ε) * Λc * γ ^ (-(1 / 2 : ℝ))
      let pp : ℝ := (1 + ε) * Λc * γ ^ (-(1 / 2 : ℝ))
      let θ : ℝ := deriv Υ Λc * Real.sqrt γ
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
        (((d : ℝ) + γ : ℝ) : EReal) - dmin ≤ ((2 * (1 + ε) * θ : ℝ) : EReal) := by
  have : NeZero d := ⟨by omega⟩
  intro Υ ε hε hε₁
  obtain ⟨γ₁, hγ₁, H₁⟩ := order_of_separation_uniform_of_steps d hd cstar hcstar hlow hcrit Υ ε hε hε₁
  obtain ⟨γ₂, hγ₂, H₂⟩ := terminal_clauses_uniform_of_steps d hd cstar hcstar hlow hcrit Υ ε hε hε₁
  obtain ⟨γ₃, hγ₃, H₃⟩ := orderSep_active_energy_pos d hd cstar hcstar
  refine ⟨min γ₁ (min γ₂ γ₃), by positivity, ?_⟩
  intro ρ hρ hρ₀ hΥ Λc Λt hc ht γ hγ hle pm pp θ
  simp only [le_min_iff] at hle
  obtain ⟨hpm, hmp, hpp, H₁⟩ := H₁ ρ hρ hΥ Λc hc γ hγ hle.1
  refine ⟨hpm, hmp, hpp, fun M hM hrot hzero ↦ ?_⟩
  obtain ⟨hint, ξf, hcv, hξf, hμex, H₁⟩ := H₁ M hM hrot hzero
  refine ⟨hint, ξf, hcv, hξf, hμex, fun μ hμ ↦ ?_⟩
  filter_upwards [H₁ μ hμ, H₂ ρ hρ hΥ Λc Λt hc ht γ hγ hle.2.1 M hM hrot hzero μ hμ,
    H₃ γ hγ hle.2.2 M hM hrot μ hμ] with ω h₁ h₂ h₃ ξ hξ hactive e' he' Qp Qm Am s dmin
  obtain ⟨h₄, h₅, h₆⟩ := h₁ ξ hξ hactive e' he'
  exact ⟨h₄, h₅, h₆, h₂ ξ hξ (h₃ ξ hξ hactive) e' he'⟩

/-- The property (AN) in Step B (`12-order.tex:591`): a centred Gaussian shell-zero marginal is the
hypothesis of Proposition 3.6(a) for the coordinate `ω ↦ ω 0` of the sequence. -/
private theorem hasPropertyAN_of_gaussian_zeroShellLaw (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 4)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M)
    (hG : IsCentredGaussianProcess qicm_shellCoord (ShellField.zeroShellLaw M.P).toMeasure) :
    HasPropertyAN M := by
  have hf : Measurable fun ω : ℤ → ShellField d ↦ ω 0 := measurable_pi_apply 0
  have hX (t : Vec d × Fin d × Fin d) : Measurable (qicm_shellCoord t) :=
    ShellField.measurable_eval_entry _ _ _
  refine hasPropertyAN_of_gaussian d hd cstar hcstar γ hγ M hM hrot ⟨⟨fun I ↦ ?_⟩, fun t ↦ ?_⟩
  · have hF : Measurable fun (j : ShellField d) (t : I) ↦ qicm_shellCoord t.1 j :=
      Measurable.of_eval fun t ↦ hX t
    refine ⟨(hF.comp hf).aemeasurable, ?_⟩
    have h : IsGaussian ((M.P.toMeasure.map fun ω : ℤ → ShellField d ↦ ω 0).map
        fun (j : ShellField d) (t : I) ↦ qicm_shellCoord t.1 j) :=
      (hG.1.hasGaussianLaw I).isGaussian_map
    rwa [Measure.map_map hF hf] at h
  · exact (integral_map hf.aemeasurable (hX t).aestronglyMeasurable).symm.trans (hG.2 t)

/-- Corollary 3.20 (`01-statements.tex:384-389`) from the statements of Steps 6 and 8(b): the
conclusion is the statement of `terminal_order`. -/
theorem terminal_order_of_steps (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hlow : LowerProfileInput d hd cstar hcstar)
    (hcrit : BelowCriticalInput d hd cstar hcstar) :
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
        (((d : ℝ) + γ : ℝ) : EReal) - dmin ≤ ((2 * (1 + ε) * θ : ℝ) : EReal)) := by
  have : NeZero d := ⟨by omega⟩
  have huni := terminal_order_uniform_of_steps d hd cstar hcstar hlow hcrit
  have hgauss := gaussian_shell_coefficients d hd cstar hcstar
  refine ⟨fun ρ hρ ↦ ?_, hgauss, fun ε hε hε₁ ↦ ?_⟩
  · intro hρ₀
    obtain ⟨Λc, Λt, hc, ht, h₀, hct, -⟩ := strainProfile_critical_terminal cstar ρ hρ₀
    refine ⟨Λc, Λt, hc, ht, h₀, hct, fun ε hε hε₁ ↦ ?_⟩
    obtain ⟨γε, hγε, H⟩ := huni (strainProfile cstar ρ hρ₀) ε hε hε₁
    exact ⟨γε, hγε, fun γ hγ hle ↦ H ρ hρ rfl Λc Λt hc ht γ hγ hle⟩
  · obtain ⟨γ₁, hγ₁, H⟩ := huni (fun t ↦ t ^ 2 / (2 * (d + 2))) ε hε hε₁
    have h₀ : 0 < Real.sqrt (2 * d * (d + 2)) := by positivity
    obtain ⟨γ₂, hγ₂, H₂⟩ := exists_order_range_threshold
      (mul_pos (by linarith only [hε₁] : 0 < 1 - ε) h₀) ((1 + ε) * Real.sqrt (2 * d * (d + 2)))
    refine ⟨min (min γ₁ γ₂) (1 / 4), by positivity, fun γ hγ hle ↦ ?_⟩
    intro Λc pm pp θ
    simp only [le_min_iff] at hle
    obtain ⟨hpm, hpp⟩ := H₂ γ hγ hle.1.2
    refine ⟨hpm, mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith only [hε]) h₀)
      (Real.rpow_pos_of_pos hγ _), hpp, fun M hM hrot hG ↦ ?_⟩
    have hρ : IsModelZeroShellLaw cstar (ShellField.zeroShellLaw M.P) :=
      ⟨hcstar, M, ⟨rfl, hM.2⟩, hrot, rfl⟩
    obtain ⟨hc, hΥ, ht, hder⟩ := hgauss _ hρ hG
    obtain ⟨-, -, -, H⟩ := H _ (isShellLaw_of_isModelZeroShellLaw hρ) (funext hΥ) _ _ hc ht
      γ hγ hle.1.1
    rw [← funext hΥ, hder] at H
    obtain ⟨hint, ξf, hcv, hξf, hμex, H⟩ := H M hM hrot rfl
    have hAN := hasPropertyAN_of_gaussian_zeroShellLaw d hd cstar hcstar γ ⟨hγ, hle.2⟩ M hM hrot hG
    exact ⟨hint, ξf, hcv, hξf, hμex, fun μ hμ ↦ (H μ hμ).mono fun ω h ξ hξ ↦
      h ξ hξ (.inr (.inl hAN))⟩

end QuenchedIntermittency
