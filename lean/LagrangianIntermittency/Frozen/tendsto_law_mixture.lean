module

import LagrangianIntermittency.Provider.tendsto_law_mixture
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.pathDissipation
public import LagrangianIntermittency.Frozen.Defs.pathMaxIncrement
public import MatrixChaos.Frozen.Defs.brownianSL
public import SpontaneousStochasticity.Brown.Path
public import LagrangianIntermittency.Frozen.Defs.lagExpect

/-! # `tendsto_law_mixture`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:388-392`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

/-- Corollary 3.19(a) (`01-statements.tex:388–392`), `e.L.mixture`: in law, `3^{−n}𝖬_{τ_n} → √2|F_λξ|Z`,
`3^{−n}𝖬*_{τ_n} → √2|F_λξ|β*` (`β* = sup_{0≤s≤1}|β_s|`), `A_{τ_n}/(2τ_n σ̄_m) → e^{−λ}|F_λξ|²`, with `Z`
standard Gaussian and `β` a standard real Brownian motion, each independent of `F_λ`; and `e^{−λ}|F_λξ|²` has
the law of `exp(2√b N − 2bλ)`, `N` centred Gaussian of variance `λ`, `b = 1/(d+2)`. -/
theorem tendsto_law_mixture (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) :
    haveI : NeZero d := ⟨by omega⟩
    let E : ℕ → ((ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0∞) → ℝ≥0∞ := fun N G ↦
      lagExpect (M N) hd (hγ N) (m N) G
    let τ : ℕ → ℝ := fun N ↦ diffusiveTime (M N) (n N)
    let U : ℕ → Set (Vec d) := fun N ↦ cube 0 (m N)
    let u : ℕ → (ℤ → ShellField d) → Vec d → ℝ := fun N ↦ continuousSolution (M N) (m N) ξ
    let g : ℕ → (ℤ → ShellField d) → Vec d → Vec d := fun N ω ↦
      solutionGrad (cube 0 (m N)) (cube_isDomain 0 (m N)) (coeffField (M N).nu (m N) ω)
        (coeffField_isUniformlyElliptic (M N).nu_pos (m N) ω (cube_isDomain 0 (m N)).2.1) ξ 0
    let b : ℝ := 1 / ((d : ℝ) + 2)
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
      let F : Ω₀ → Mat d := MatrixChaos.brownianSL hG₀ lam.toNNReal
      (∀ f : ℝ →ᵇ ℝ≥0, Tendsto (fun N ↦ E N fun ω w ↦
          f ((3 : ℝ) ^ (-n N) * pathIncrement (U N) (u N ω) (τ N).toNNReal w)) atTop
        (𝓝 (∫⁻ ω₀, ∫⁻ z, f (Real.sqrt 2 * Book.Ch02.vecNorm (matVecMul (F ω₀) ξ) * z)
          ∂gaussianReal 0 1 ∂P₀))) ∧
      (∀ f : ℝ →ᵇ ℝ≥0, Tendsto (fun N ↦ E N fun ω w ↦
          f ((3 : ℝ) ^ (-n N) * (pathMaxIncrement (U N) (u N ω) (τ N).toNNReal w).toReal)) atTop
        (𝓝 (∫⁻ ω₀, ∫⁻ w, f (Real.sqrt 2 * Book.Ch02.vecNorm (matVecMul (F ω₀) ξ) *
          ⨆ s : Set.Icc (0 : ℝ≥0) 1, |w s|) ∂brownianMotion 0 ∂P₀))) ∧
      (∀ f : ℝ →ᵇ ℝ≥0, Tendsto (fun N ↦ E N fun ω w ↦
          f ((pathDissipation (U N) (M N).nu (g N ω) (τ N).toNNReal w).toReal /
            (2 * τ N * sigmaBar (M N) (m N)))) atTop
        (𝓝 (∫⁻ ω₀, f (Real.exp (-lam) * vecNormSq (matVecMul (F ω₀) ξ)) ∂P₀))) ∧
      P₀.map (fun ω₀ ↦ Real.exp (-lam) * vecNormSq (matVecMul (F ω₀) ξ)) =
        (gaussianReal 0 lam.toNNReal).map
          (fun z ↦ Real.exp (2 * Real.sqrt b * z - 2 * b * lam)) :=
  by exact LagrangianIntermittency.Provider.tendsto_law_mixture d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hmn hϱ lam hlam hlim ξ hξ

end

end LagrangianIntermittency
