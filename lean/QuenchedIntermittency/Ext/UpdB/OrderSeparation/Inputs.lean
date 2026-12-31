module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.sphereProb
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import QuenchedIntermittency.Frozen.Defs.IsShellLaw
public import QuenchedIntermittency.Frozen.Defs.criticalCoeff
public import QuenchedIntermittency.Order.isModelZeroShellLaw_of_isShellLaw

/-! # The two inputs of Step 9 which are proved separately

`sections/12-order.tex:263-408` (Step 6) and `428-518` (Step 8(b)). For fixed `d` and `c*`, the
propositions below are the statements of `structureFn_lower_profile` and
`spatialAvg_coincide_below_critical`. They are hypotheses of the conditional theorems `..._of_steps`
only; a proof of either statement is a term of the proposition.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

/-- The statement of Step 6 (`structureFn_lower_profile`), for fixed `d` and `c*`. -/
@[expose] def LowerProfileInput (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) : Prop :=
    haveI : NeZero d := ⟨by omega⟩
    ∀ Λ₀ Λ₁ : ℝ, 0 < Λ₀ → Λ₀ < Λ₁ → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    ∃ cm : ℝ, 0 < cm ∧ cm ≤ 1 ∧ ∃ γlo : ℝ, 0 < γlo ∧ 2 ≤ Λ₀ * γlo ^ (-(1 / 2 : ℝ)) ∧
      Λ₁ * γlo ^ (-(1 / 2 : ℝ)) ≤ γlo ^ (-(3 / 4 : ℝ)) ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γlo →
      ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar)
        (hRot : IsRotationInvariant M),
      (∀ (p : ℝ), 2 ≤ p → ∀ (N : ℤ), 2 ≤ N →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p) M.P.toMeasure) ∧
      ∀ t ∈ Set.Icc Λ₀ Λ₁,
        let p : ℝ := t * γ ^ (-(1 / 2 : ℝ))
        let ρ := ShellField.zeroShellLaw M.P
        have hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
        let Υ : ℝ := strainProfile cstar ρ hρ t
        (∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ (Mi : ℤ) (hM : 2 ≤ Mi) (s : ℤ), 0 ≤ s →
          ∀ hs : s ≤ Mi - 2,
            ENNReal.ofReal (cm ^ p * (3 : ℝ) ^ ((1 - ε) * Υ * s)) *
                inviscidStructureFn M e' p (Mi - s) (by omega) ≤
              inviscidStructureFn M e' p Mi hM) ∧
        (∃ x : ℝ, IsInviscidExponent M p x) ∧
        ∀ x : ℝ, IsInviscidExponent M p x → (1 - ε) * Υ ≤ x ∧ x ≤ (1 + ε) * Υ

/-- The statement of Step 8(b) (`spatialAvg_coincide_below_critical`), for fixed `d` and `c*`. -/
@[expose] def BelowCriticalInput (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) : Prop :=
    haveI : NeZero d := ⟨by omega⟩
    ∀ (Υ : ℝ → ℝ) (Λ : ℝ), 0 < Λ →
    ∃ γcr : ℝ, 0 < γcr ∧
    ∀ (ρ : ProbabilityMeasure (ShellField d)) (hρ : IsShellLaw cstar ρ),
      have hρ₀ := isModelZeroShellLaw_of_isShellLaw hcstar hρ
      strainProfile cstar ρ hρ₀ = Υ → (Λ : EReal) < criticalCoeff cstar ρ hρ₀ →
    ∀ γ : ℝ, 0 < γ → γ ≤ γcr →
      2 ≤ Λ * γ ^ (-(1 / 2 : ℝ)) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ShellField.zeroShellLaw M.P = ρ →
      let pmax : ℝ := Λ * γ ^ (-(1 / 2 : ℝ))
      (∀ p ∈ Set.Icc (2 : ℝ) pmax, ∀ (N : ℤ), 2 ≤ N →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p) M.P.toMeasure) ∧
      ∃ ξf μf : ℝ → ℝ,
      (∀ p ∈ Set.Icc (2 : ℝ) pmax, ∀ x : ℝ, IsInviscidExponent M p x ↔ x = ξf p) ∧
      (∀ q ∈ Set.Icc (1 : ℝ) (pmax / 2), ∀ x : ℝ, IsDissipationExponent M q x ↔ x = μf q) ∧
      (∃ μ, IsEnergyMeasure M 0 μ) ∧
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      (∀ q ∈ Set.Icc (1 : ℝ) (pmax / 2), ∀ (N : ℤ), 2 ≤ N →
        Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
          ∫ ξ, vecDot (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))
            (matVecMul (((volume (cube (latticePt (-N) (y : Fin d → ℤ)) (-N))).toReal)⁻¹ •
              μ ω (cube (latticePt (-N) (y : Fin d → ℤ)) (-N)))
              (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))) ^ q ∂sphereProb d) M.P.toMeasure) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (m' : ℤ) (z : Fin d → ℤ),
        cube (latticePt m' z) m' ⊆ cube (0 : Vec d) (-2) →
        let I : ℕ → Set (Fin d → ℤ) := fun k ↦
          {y | latticePt (-((k : ℤ) + 2)) y ∈ cube (latticePt m' z) m'}
        let Q : ℕ → (Fin d → ℤ) → Set (Vec d) := fun k y ↦
          cube (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2))
        ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          0 < vecDot ξ (matVecMul (μ ω (cube (latticePt m' z) m')) ξ) →
          (∀ p ∈ Set.Icc (2 : ℝ) pmax,
            Tendsto (fun k : ℕ ↦ ENNReal.log (ENNReal.ofReal (cellAvg (I k) fun y ↦
                Book.Ch02.vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-((k : ℤ) + 2)) y)
                  (-((k : ℤ) + 2)) ω) ξ) ^ p)) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ))
              atTop (𝓝 (ξf p : EReal))) ∧
          ∀ q ∈ Set.Icc (1 : ℝ) (pmax / 2),
            Tendsto (fun k : ℕ ↦ ENNReal.log (ENNReal.ofReal (cellAvg (I k) fun y ↦
                vecDot ξ (matVecMul (((volume (Q k y)).toReal)⁻¹ • μ ω (Q k y)) ξ) ^ q)) *
                ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ))
              atTop (𝓝 (μf q : EReal))

end QuenchedIntermittency
