module

import LagrangianIntermittency.Provider.tendsto_law_path
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.pathDissipation
public import LagrangianIntermittency.Frozen.Defs.pathIncrement
public import MatrixChaos.Frozen.Defs.brownianSL
public import SpontaneousStochasticity.Brown.Path
public import LagrangianIntermittency.Frozen.Defs.lagExpect
public import LagrangianIntermittency.Frozen.Defs.windowOf

/-! # `tendsto_law_path`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:366-380`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

open scoped Classical in
/-- Theorem 3.18 (`01-statements.tex:366–380`), the law along the path. For `t₀ > 0`, with
`X̃_s = 3^{−n}(X_{sτ_n∧T} − X_0)`, `𝖬̃_s = 3^{−n}𝖬_{sτ_n}`, `Ã_s = 3^{−2n}A_{sτ_n}` on `[0,t₀]`
(`e.L.rescaled`, `T = T(□_m)`, `u = u_m[ξ]`, `A` with AZ's representative `solutionGrad` of `∇u`): the
dissipation window is a genuine element of `C([0,t₀])` almost surely (first clause); (a)
`(𝔹_Q, 𝕐_Q, X̃) → (F_λ, e^{−λ}F_λᵗF_λ, √2 W)` in law, `W` independent of `F_λ`; (b) `e.L.affine` in
probability; and `e.L.law`: `(𝔹_Q, 𝕐_Q, X̃, 𝖬̃, Ã) → (F_λ, e^{−λ}F_λᵗF_λ, √2W, √2 F_λξ·W, (2s|F_λξ|²)_s)` in
law. -/
theorem tendsto_law_path (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    haveI : NeZero d := ⟨by omega⟩
    let E : ℕ → ((ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0∞) → ℝ≥0∞ := fun N G ↦
      lagExpect (M N) hd (hγ N) (m N) G
    let τ : ℕ → ℝ := fun N ↦ diffusiveTime (M N) (n N)
    let U : ℕ → Set (Vec d) := fun N ↦ cube 0 (m N)
    let u : ℕ → (ℤ → ShellField d) → Vec d → ℝ := fun N ↦ continuousSolution (M N) (m N) ξ
    let g : ℕ → (ℤ → ShellField d) → Vec d → Vec d := fun N ω ↦
      solutionGrad (cube 0 (m N)) (cube_isDomain 0 (m N)) (coeffField (M N).nu (m N) ω)
        (coeffField_isUniformlyElliptic (M N).nu_pos (m N) ω (cube_isDomain 0 (m N)).2.1) ξ 0
    let Q : ℕ → ContinuousPath (Vec d) → Set (Vec d) := fun N w ↦
      cube (latticePt (n N) (cellOf (n N) (w 0))) (n N)
    let B : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → Mat d := fun N ω w ↦
      cubeMatrix (M N).nu_pos (m N) 0 (Q N w) ω
    let Y : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → Mat d := fun N ω w ↦
      energyTensor (M N) (m N) (Q N w) ω
    let Xt : ℕ → ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) t₀, Vec d) := fun N w ↦
      windowOf 0 t₀ (τ N) fun t ↦ (3 : ℝ) ^ (-n N) • (w (stoppedTime (U N) t w) - w 0)
    let Mt : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) t₀, ℝ) :=
      fun N ω w ↦ windowOf 0 t₀ (τ N) fun t ↦ (3 : ℝ) ^ (-n N) * pathIncrement (U N) (u N ω) t w
    let Af : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0 → ℝ := fun N ω w t ↦
      (3 : ℝ) ^ (-(2 * n N)) * (pathDissipation (U N) (M N).nu (g N ω) t w).toReal
    let At : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) t₀, ℝ) :=
      fun N ω w ↦ windowOf 0 t₀ (τ N) (Af N ω w)
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
      let F : Ω₀ → Mat d := MatrixChaos.brownianSL hG₀ lam.toNNReal
      let BW : Measure (ContinuousPath (Vec d)) :=
        (Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure
      let W : ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) t₀, Vec d) := fun w ↦
        windowOf 0 t₀ 1 fun t ↦ w t
      (∀ N, E N (fun ω w ↦ if Continuous (fun s : Set.Icc (0 : ℝ) t₀ ↦
          Af N ω w ((s : ℝ) * τ N).toNNReal) then 1 else 0) = 1) ∧
      (∀ f : (Mat d × Mat d × C(Set.Icc (0 : ℝ) t₀, Vec d)) →ᵇ ℝ≥0,
        Tendsto (fun N ↦ E N fun ω w ↦ f (B N ω w, Y N ω w, Xt N w)) atTop
          (𝓝 (∫⁻ ω₀, ∫⁻ w, f (F ω₀, Real.exp (-lam) • ((F ω₀).transpose * F ω₀), W w) ∂BW
            ∂P₀))) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ E N fun ω w ↦
          if ENNReal.ofReal ε < ⨆ s ∈ Set.Icc (0 : ℝ) t₀, ENNReal.ofReal
              |(3 : ℝ) ^ (-n N) * pathIncrement (U N) (u N ω) (s * τ N).toNNReal w -
                vecDot (matVecMul (B N ω w) ξ) ((3 : ℝ) ^ (-n N) •
                  (w (stoppedTime (U N) (s * τ N).toNNReal w) - w 0))|
          then 1 else 0) atTop (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ E N fun ω w ↦
          if ENNReal.ofReal ε < ⨆ s ∈ Set.Icc (0 : ℝ) t₀, ENNReal.ofReal
              |Af N ω w (s * τ N).toNNReal - 2 * s * vecNormSq (matVecMul (B N ω w) ξ)|
          then 1 else 0) atTop (𝓝 0)) ∧
      ∀ f : (Mat d × Mat d × C(Set.Icc (0 : ℝ) t₀, Vec d) × C(Set.Icc (0 : ℝ) t₀, ℝ) ×
          C(Set.Icc (0 : ℝ) t₀, ℝ)) →ᵇ ℝ≥0,
        Tendsto (fun N ↦ E N fun ω w ↦ f (B N ω w, Y N ω w, Xt N w, Mt N ω w, At N ω w)) atTop
          (𝓝 (∫⁻ ω₀, ∫⁻ w, f (F ω₀, Real.exp (-lam) • ((F ω₀).transpose * F ω₀), W w,
              windowOf 0 t₀ 1 (fun t ↦ vecDot (matVecMul (F ω₀) ξ) (w t)),
              windowOf 0 t₀ 1 (fun t ↦ 2 * (t : ℝ) * vecNormSq (matVecMul (F ω₀) ξ))) ∂BW
            ∂P₀)) :=
  by exact LagrangianIntermittency.Provider.tendsto_law_path d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hmn hϱ lam hlam hlim ξ hξ t₀ ht₀

end

end LagrangianIntermittency
