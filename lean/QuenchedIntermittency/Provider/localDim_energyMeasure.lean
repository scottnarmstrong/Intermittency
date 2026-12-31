module

import QuenchedIntermittency.Ext.UpdB.LocalDim.Joint
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidSolution
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import QuenchedIntermittency.Frozen.Defs.lowerOscillationOrder
public import QuenchedIntermittency.Frozen.Defs.roughestExponent
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import QuenchedIntermittency.Frozen.Defs.upperOscillationOrder

/-! Proof of `QuenchedIntermittency.localDim_energyMeasure`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency.Provider

noncomputable section

/-- Theorem 3.17 (`01-statements.tex:335–347`), as printed: for `γ ≤ γ_B`, (a) the identities
(e.l.identity) at every `x ∈ D` for every unit `ξ`, and the lower bound
`dim_loc(μ_ξ, x) ≥ d + γ − 2 + 2s(ξ)` on `A_*` for `μ_ξ(A_*) > 0`; for `γ ≤ γ_5`, with `P, t, b` as
in Theorem 3.15(c), a point of `A_*` with `dim_loc(μ_ξ, x) ≤ d + γ − 2b`, and (e.l.least). The
witnesses are those of `localDim_energyMeasure_joint`, of which this is the projection. -/
theorem localDim_energyMeasure (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA Creg : ℝ, 0 < γA ∧ 1 ≤ Creg ∧
    ∀ κ : ℝ, 2 / 3 < κ → κ < 1 →
    ∃ γB γq γ₅ crg cflat C : ℝ,
      0 < γ₅ ∧ γ₅ ≤ γq ∧ γq ≤ γB ∧ γB ≤ γA ∧
      0 < cflat ∧ cflat ≤ 1 ∧ cflat ≤ crg ∧ 0 < C ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      (∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (∃ μ, IsEnergyMeasure M 0 μ) ∧
        (∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
          ∀ᵐ ω ∂M.P.toMeasure, ∀ (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1),
            (∀ (x : Vec d) (hx : x ∈ cube (0 : Vec d) 0),
              let u := inviscidSolution 0 ξ ω
              ∃ hu : ∀ᶠ r in 𝓝[>] (0 : ℝ), MemLp u 2 (volume.restrict (Metric.ball x r)),
                MatrixChaos.lowerLocalDim (slopeEnergyMeasure ξ (μ ω)) x =
                  (((d : ℝ) + γ - 2 : ℝ) : EReal) + 2 * lowerOscillationOrder ξ hξ ω x hx hu ∧
                MatrixChaos.upperLocalDim (slopeEnergyMeasure ξ (μ ω)) x =
                  (((d : ℝ) + γ - 2 : ℝ) : EReal) + 2 * upperOscillationOrder ξ hξ ω x hx hu) ∧
            (0 < vecDot ξ (matVecMul (μ ω (cube 0 (-2))) ξ) → ∀ x ∈ cube (0 : Vec d) (-2),
              (((d : ℝ) + γ - 2 : ℝ) : EReal) + 2 * roughestExponent ξ hξ ω ≤
                MatrixChaos.lowerLocalDim (slopeEnergyMeasure ξ (μ ω)) x))) ∧
      (γ ≤ γ₅ →
        let h : ℝ := blockLength κ γ
        let P : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
        let t : ℝ := (1 - h ^ (-(1 / 2 : ℝ))) * P
        3 ≤ P ∧ 2 ≤ t ∧ t < P ∧
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (∀ p, (p = P ∨ p = t) → ∀ (N : ℤ), 2 ≤ N →
          ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
            Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
              Book.Ch02.vecNorm (matVecMul (matTranspose
                (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p) M.P.toMeasure) ∧
        ∃ (ξP ξt : ℝ), IsInviscidExponent M P ξP ∧ IsInviscidExponent M t ξt ∧
          let b : ℝ := (ξP - ξt) / (P - t)
          γ * P / (d + 2) * (1 - C / Real.sqrt h) ≤ b ∧
          1 - b ≤ 1 - cflat / (d + 2) * (1 - C / Real.sqrt h) * Real.sqrt (γ / h) ∧
          ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
          ∀ᵐ ω ∂M.P.toMeasure, ∀ (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1),
            0 < vecDot ξ (matVecMul (μ ω (cube 0 (-2))) ξ) →
            (((1 - Creg * Real.sqrt γ : ℝ) : EReal) ≤ roughestExponent ξ hξ ω ∧
              roughestExponent ξ hξ ω ≤ ((1 - b : ℝ) : EReal)) ∧
            let dims : Vec d → EReal := MatrixChaos.lowerLocalDim (slopeEnergyMeasure ξ (μ ω))
            let dmin : EReal := ⨅ x ∈ cube (0 : Vec d) (-2), dims x
            (∃ x ∈ cube (0 : Vec d) (-2), dims x ≤ (((d : ℝ) + γ - 2 * b : ℝ) : EReal)) ∧
            (((d : ℝ) + γ - 2 * Creg * Real.sqrt γ : ℝ) : EReal) ≤ dmin ∧
            dmin ≤ (((d : ℝ) + γ - 2 * cflat / (d + 2) * (1 - C / Real.sqrt h) *
              Real.sqrt (γ / h) : ℝ) : EReal)) := by
  obtain ⟨γA, Creg, hγA, hCreg, hJ⟩ := localDim_energyMeasure_joint d hd cstar hcstar
  refine ⟨γA, Creg, hγA, hCreg, fun κ hκ₁ hκ₂ ↦ ?_⟩
  obtain ⟨γB, γq, γ₅, crg, cflat, C, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hγ⟩ := hJ κ hκ₁ hκ₂
  refine ⟨γB, γq, γ₅, crg, cflat, C, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, fun γ hγ₀ hγB ↦ ?_⟩
  obtain ⟨ha, hb⟩ := hγ γ hγ₀ hγB
  refine ⟨ha, fun hγ₅ ↦ ?_⟩
  obtain ⟨hP, ht, htP, hM⟩ := hb hγ₅
  refine ⟨hP, ht, htP, fun M hM' hRot ↦ ?_⟩
  obtain ⟨hint, ξP, ξt, hξP, hξt, hsec₁, hsec₂, -, hT⟩ := hM M hM' hRot
  exact ⟨hint, ξP, ξt, hξP, hξt, hsec₁, hsec₂, hT⟩

end

end QuenchedIntermittency.Provider
