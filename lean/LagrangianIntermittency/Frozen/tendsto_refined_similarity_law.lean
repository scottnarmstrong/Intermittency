module

import LagrangianIntermittency.Provider.tendsto_refined_similarity_law
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.pathDissipation
public import LagrangianIntermittency.Frozen.Defs.pathIncrement
public import MatrixChaos.Frozen.Defs.brownianSL
public import SpontaneousStochasticity.Brown.Path
public import LagrangianIntermittency.Frozen.Defs.lagExpect
public import LagrangianIntermittency.Frozen.Defs.windowOf

/-! # `tendsto_refined_similarity_law`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:414-420`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

open scoped Classical in
/-- Corollary 3.20 (`01-statements.tex:414–420`), refined similarity along the path in law. For `0 < ε < t₀`:
`Θ_s = 𝖬_{sτ_n} A_{sτ_n}^{−1/2}` on `[ε,t₀]` on `{A_{ετ_n} > 0}`, `Θ = 0` off it; the probability of
`{A_{ετ_n} = 0}` tends to `0`; in `C([ε,t₀])²`,
`(Θ, (A_{sτ_n}/(2sτ_nσ̄_m))_s) → ((β_s/√s)_s, (e^{−λ}|F_λξ|²)_s)` in law (`β` a standard real Brownian motion
independent of `F_λ`); and `(𝖬_{τ_n}A_{τ_n}^{−1/2}, A_{τ_n}/(2τ_nσ̄_m))`, the first entry `0` where
`A_{τ_n} = 0`, tends in law to `(Z, e^{−λ}|F_λξ|²)`, `Z` standard Gaussian independent of `F_λ`. The windows
of `A` are genuine elements of `C([ε,t₀])` almost surely (first clause). -/
theorem tendsto_refined_similarity_law (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) (ε t₀ : ℝ) (hε : 0 < ε) (hεt : ε < t₀) :
    haveI : NeZero d := ⟨by omega⟩
    let E : ℕ → ((ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0∞) → ℝ≥0∞ := fun N G ↦
      lagExpect (M N) hd (hγ N) (m N) G
    let τ : ℕ → ℝ := fun N ↦ diffusiveTime (M N) (n N)
    let U : ℕ → Set (Vec d) := fun N ↦ cube 0 (m N)
    let u : ℕ → (ℤ → ShellField d) → Vec d → ℝ := fun N ↦ continuousSolution (M N) (m N) ξ
    let g : ℕ → (ℤ → ShellField d) → Vec d → Vec d := fun N ω ↦
      solutionGrad (cube 0 (m N)) (cube_isDomain 0 (m N)) (coeffField (M N).nu (m N) ω)
        (coeffField_isUniformlyElliptic (M N).nu_pos (m N) ω (cube_isDomain 0 (m N)).2.1) ξ 0
    let A : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0 → ℝ≥0∞ := fun N ω w t ↦
      pathDissipation (U N) (M N).nu (g N ω) t w
    let θf : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0 → ℝ := fun N ω w t ↦
      pathIncrement (U N) (u N ω) t w / Real.sqrt (A N ω w t).toReal
    let Df : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0 → ℝ := fun N ω w t ↦
      (A N ω w t).toReal / (2 * (t : ℝ) * sigmaBar (M N) (m N))
    let Θ : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → C(Set.Icc ε t₀, ℝ) := fun N ω w ↦
      if 0 < A N ω w (ε * τ N).toNNReal then windowOf ε t₀ (τ N) (θf N ω w) else 0
    let D : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → C(Set.Icc ε t₀, ℝ) := fun N ω w ↦
      windowOf ε t₀ (τ N) (Df N ω w)
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
      let F : Ω₀ → Mat d := MatrixChaos.brownianSL hG₀ lam.toNNReal
      (∀ N, E N (fun ω w ↦
          if Continuous (fun s : Set.Icc ε t₀ ↦ Df N ω w ((s : ℝ) * τ N).toNNReal) ∧
            (0 < A N ω w (ε * τ N).toNNReal →
              Continuous (fun s : Set.Icc ε t₀ ↦ θf N ω w ((s : ℝ) * τ N).toNNReal))
          then 1 else 0) = 1) ∧
      Tendsto (fun N ↦ E N fun ω w ↦ if A N ω w (ε * τ N).toNNReal = 0 then 1 else 0) atTop
        (𝓝 0) ∧
      (∀ f : (C(Set.Icc ε t₀, ℝ) × C(Set.Icc ε t₀, ℝ)) →ᵇ ℝ≥0,
        Tendsto (fun N ↦ E N fun ω w ↦ f (Θ N ω w, D N ω w)) atTop
          (𝓝 (∫⁻ ω₀, ∫⁻ w, f (windowOf ε t₀ 1 (fun t ↦ w t / Real.sqrt t),
              windowOf ε t₀ 1 (fun _ ↦ Real.exp (-lam) * vecNormSq (matVecMul (F ω₀) ξ)))
            ∂brownianMotion 0 ∂P₀))) ∧
      ∀ f : (ℝ × ℝ) →ᵇ ℝ≥0,
        Tendsto (fun N ↦ E N fun ω w ↦
            f (if A N ω w (τ N).toNNReal = 0 then 0 else θf N ω w (τ N).toNNReal,
              Df N ω w (τ N).toNNReal)) atTop
          (𝓝 (∫⁻ ω₀, ∫⁻ z, f (z, Real.exp (-lam) * vecNormSq (matVecMul (F ω₀) ξ))
            ∂gaussianReal 0 1 ∂P₀)) :=
  by exact LagrangianIntermittency.Provider.tendsto_refined_similarity_law d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hmn hϱ lam hlam hlim ξ hξ ε t₀ hε hεt

end

end LagrangianIntermittency
