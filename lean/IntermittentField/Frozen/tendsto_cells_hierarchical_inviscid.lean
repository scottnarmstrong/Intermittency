module

import IntermittentField.Provider.tendsto_cells_hierarchical_inviscid
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.SamplingTree_IsSamplingLaw
public import IntermittentField.Frozen.Defs.SamplingTree_buffer
public import IntermittentField.Frozen.Defs.height
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsTreeData
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.brownianSL
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix

/-! # `tendsto_cells_hierarchical_inviscid`

Source: *The intermittent field*, `sections/01-statements.tex:284-300`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 3.6(b) at `ν = 0`: hierarchical sampling. Sampling trees `S N` with the same rooted tree
(root, parent map) and the same rules (uniform or prescribed), buffers `≤ Kb`; the sampled cells
have the law `π N` (`IsSamplingLaw`). `λ_{vw} = λ(v ∧ w)` is the largest `λ(u)` over the common
ancestors `u` of `v` and `w` (`λ` is nondecreasing down the tree, so this is `λ` of the last common
ancestor). -/
theorem tendsto_cells_hierarchical_inviscid (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (V : ℕ) (Kb : ℕ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (S : ℕ → SamplingTree d V)
    (hroot : ∀ N, (S N).root = (S 0).root) (hpar : ∀ N, (S N).parent = (S 0).parent)
    (hrule : ∀ N v, ((S N).addr v).isSome = ((S 0).addr v).isSome)
    (hbuf : ∀ N, (S N).buffer ≤ Kb)
    (Mγ : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (hMγ : ∀ᶠ N in atTop, IsEnergyMeasure (M N) (S N).outer (Mγ N))
    (lam : Fin V → ℝ)
    (hlim : ∀ v, Tendsto (fun N ↦ height 0 (γ N) cstar (S N).outer ((S N).scale v))
      atTop (𝓝 (lam v)))
    (π : ℕ → PMF (Fin V → Fin d → ℤ)) (hπ : ∀ N, (S N).IsSamplingLaw (π N)) :
    haveI : NeZero d := ⟨by omega⟩
    let lam₂ : Fin V → Fin V → ℝ := fun v w ↦
      ⨆ u : {u : Fin V // (∃ k : ℕ, (S 0).parent^[k] v = u) ∧ ∃ k : ℕ, (S 0).parent^[k] w = u},
        lam u
    let X : ℕ → (Fin V → Fin d → ℤ) × (ℤ → ShellField d) → Fin V → Mat d × Mat d :=
      fun N p v ↦
        (inviscidCellMatrix (S N).outer (latticePt ((S N).scale v) (p.1 v)) ((S N).scale v) p.2,
          ((volume (cube (latticePt ((S N).scale v) (p.1 v)) ((S N).scale v))).toReal)⁻¹ •
            Mγ N p.2 (cube (latticePt ((S N).scale v) (p.1 v)) ((S N).scale v)))
    MatrixChaos.IsTreeData lam lam₂ ∧
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (T : MatrixChaos.RootedMetricTree V), T.height = lam → T.branchHeight = lam₂ →
    ∀ (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Ξ : Sym2 T.V → Ω₁ → Mat d),
      MatrixChaos.IsEdgeFamily T P₁ Ξ P₀ (MatrixChaos.brownianSL hG₀) →
      let Y : Ω₁ → Fin V → Mat d × Mat d := fun ω v ↦
        (T.edgeProduct (fun E ↦ Ξ E ω) (T.mark v),
          Real.exp (-lam v) • ((T.edgeProduct (fun E ↦ Ξ E ω) (T.mark v)).transpose *
            T.edgeProduct (fun E ↦ Ξ E ω) (T.mark v)))
      (∀ᶠ N in atTop, AEMeasurable (X N) ((π N).toMeasure.prod (M N).P.toMeasure)) ∧
      (∀ g : (Fin V → Mat d × Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ p, g (X N p) ∂(π N).toMeasure.prod (M N).P.toMeasure) atTop
          (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ g : (Fin V → Mat d × Mat d) → ℝ, Continuous g →
        (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
        (∀ᶠ N in atTop,
          Integrable (fun p ↦ g (X N p)) ((π N).toMeasure.prod (M N).P.toMeasure)) ∧
        Integrable (fun ω ↦ g (Y ω)) P₁ ∧
        Tendsto (fun N ↦ ∫ p, g (X N p) ∂(π N).toMeasure.prod (M N).P.toMeasure) atTop
          (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ g : (Fin V → Mat d × Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ q, (∫ ω, g (X N (q, ω)) ∂(M N).P.toMeasure -
            ∫ ω, g (Y ω) ∂P₁) ^ 2 ∂(π N).toMeasure) atTop (𝓝 0)) :=
  by exact IntermittentField.Provider.tendsto_cells_hierarchical_inviscid d hd cstar hcstar V Kb γ hγ hγ0 M hM hRot S hroot hpar hrule hbuf Mγ hMγ lam hlim π hπ

end

end IntermittentField
