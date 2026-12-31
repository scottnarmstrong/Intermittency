module

public import IntermittentField.Genealogy.Translated.Main
public import IntermittentField.Genealogy.Split.Main.Induct

/-! # Proof of `IntermittentField.tendsto_cells_translated` (Theorem 3.6(a), `ν > 0`)

Lemma 9.2 for every `k ≥ 1` (`gnsplit_L2`) applied to `tendsto_cells_translated_of_split`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

theorem tendsto_cells_translated (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (k : ℕ) (hk : 1 ≤ k) (K R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m : ℕ → ℤ) (n : ℕ → Fin k → ℤ)
    (hn : ∀ N i, n N i ≤ m N - 2)
    (hϱ : ∀ N i, molecularRatio (M N).nu (γ N) cstar (n N i + 2) ≤ R)
    (μ : ℕ → Measure (Vec d)) (hμ : ∀ N, IsProbabilityMeasure (μ N))
    (hdens : ∀ N, μ N ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * (m N - 2)))) •
      volume.restrict (cube 0 (m N - 2)))
    (r : ℕ → Fin k → Vec d) (hr0 : ∀ N, r N ⟨0, hk⟩ = 0)
    (hr : ∀ N i, ∀ᵐ u ∂μ N, u + r N i ∈ cube 0 (m N - 2))
    (lam : Fin k → Fin k → ℝ)
    (hlim : ∀ i j, Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N)
      (pairScale (m N) (r N i) (r N j) (n N i) (n N j))) atTop (𝓝 (lam i j))) :
    haveI : NeZero d := ⟨by omega⟩
    let X : ℕ → Vec d × (ℤ → ShellField d) → Fin k → Mat d × Mat d := fun N p i ↦
      (cubeMatrix (M N).nu_pos (m N) 0
          (cube (latticePt (n N i) (cellOf (n N i) (p.1 + r N i))) (n N i)) p.2,
        energyTensor (M N) (m N)
          (cube (latticePt (n N i) (cellOf (n N i) (p.1 + r N i))) (n N i)) p.2)
    MatrixChaos.IsTreeData (fun i ↦ lam i i) lam ∧
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (T : MatrixChaos.RootedMetricTree k), T.height = (fun i ↦ lam i i) →
      T.branchHeight = lam →
    ∀ (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Ξ : Sym2 T.V → Ω₁ → Mat d),
      MatrixChaos.IsEdgeFamily T P₁ Ξ P₀ (MatrixChaos.brownianSL hG₀) →
      let Y : Ω₁ → Fin k → Mat d × Mat d := fun ω i ↦
        (T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i),
          Real.exp (-lam i i) • ((T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i)).transpose *
            T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i)))
      (∀ N, AEMeasurable (X N) ((μ N).prod (M N).P.toMeasure)) ∧
      (∀ g : (Fin k → Mat d × Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ p, g (X N p) ∂(μ N).prod (M N).P.toMeasure) atTop
          (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ g : (Fin k → Mat d × Mat d) → ℝ, Continuous g →
        (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
        (∀ᶠ N in atTop, Integrable (fun p ↦ g (X N p)) ((μ N).prod (M N).P.toMeasure)) ∧
        Integrable (fun ω ↦ g (Y ω)) P₁ ∧
        Tendsto (fun N ↦ ∫ p, g (X N p) ∂(μ N).prod (M N).P.toMeasure) atTop
          (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ g : (Fin k → Mat d × Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ u, (∫ ω, g (X N (u, ω)) ∂(M N).P.toMeasure -
            ∫ ω, g (Y ω) ∂P₁) ^ 2 ∂μ N) atTop (𝓝 0)) :=
  by
  exact tendsto_cells_translated_of_split d hd cstar hcstar (gnsplit_L2 d cstar) k hk K R γ hγ hγ0 M hM hRot
    m n hn hϱ μ hμ hdens r hr0 hr lam hlim

end

end IntermittentField.Provider
