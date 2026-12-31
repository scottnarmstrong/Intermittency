module

public import IntermittentField.Genealogy.Split.Stmt
import IntermittentField.Genealogy.Config.Scales
import IntermittentField.Genealogy.Split.Main.Core
import IntermittentField.Genealogy.Split.Seq
import IntermittentField.Heights.Profile
import IntermittentField.Propagation.Law.BlockLen

/-! # Lemma 9.2 (`l.gen.split`, `06:50-96`): the strong induction on `k`

`gnsplit_L2 d c⋆ k` is `GnsplitL2 d c⋆ k` for every `k ≥ 1`. It is enough to show that every subsequence has a further
subsequence along which (e.gen.split) holds (`tendsto_of_subseq_tendsto`): shift so that `h ≥ 1`, pass to the
subsequence of `gnsplit_config` (Step 2), and apply `gnsplit_core` (Steps 3-5). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

/-- **Lemma 9.2** (`l.gen.split`) for every number `k ≥ 1` of cells, as the induction predicate `GnsplitL2`. -/
theorem gnsplit_L2 (d : ℕ) (cstar : ℝ) : ∀ k : ℕ, 1 ≤ k → GnsplitL2 d cstar k := by
  have key : ∀ k : ℕ, GnsplitL2 d cstar k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hd hcstar hk K R γ hγ hγ0 M hM hRot m n hn hϱ μ hμ hdens r hr0 hr lam hlim Ω₀ _ P₀ _ G₀ hG₀ T hT hT₂ Ω₁ _
        P₁ _ Ξ hΞ f
      have : NeZero d := ⟨by omega⟩
      have : NeZero k := ⟨by omega⟩
      refine tendsto_of_subseq_tendsto fun ψ hψ ↦ ?_
      set κ : ℝ := 4 / 5 with hκd
      have hκ : 2 / 3 < κ ∧ κ < 1 := by norm_num [hκd]
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
        ((pglaw_blockLength_atTop (κ := κ) (by norm_num [hκd]) hγ hγ0).eventually_ge_atTop (1 : ℝ))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hψ.eventually_ge_atTop N₁)
      have hσt : Tendsto (fun N : ℕ ↦ ψ (N + N₂)) atTop atTop := hψ.comp (tendsto_add_atTop_nat N₂)
      set σ : ℕ → ℕ := fun N ↦ ψ (N + N₂) with hσd
      have hσ1 : ∀ N, 1 ≤ blockLength κ (γ (σ N)) := fun N ↦ by
        have := hN₁ (σ N) (hN₂ (N + N₂) (by omega))
        exact_mod_cast this
      obtain ⟨φ, hφ, lp, lm, near, ip, jp, lstar, c1, -, c3, c4, -, c6, c7, c8, c9, c10, c11⟩ :=
        gnsplit_config (k := k) (fun N i j ↦ pairScale (m (σ N)) (r (σ N) i) (r (σ N) j) (n (σ N) i) (n (σ N) j))
          (fun N ↦ m (σ N)) (fun N i j ↦ min_le_left _ _) (fun N ↦ (blockLength κ (γ (σ N)) : ℝ))
          (fun N ↦ by have := hσ1 N; positivity) (fun N ↦ γ (σ N)) (fun N ↦ (hγ _).le)
          ((pglaw_blockLength_mul hκ.1 hγ hγ0).comp hσt)
          (fun N a ↦ height (M (σ N)).nu (γ (σ N)) cstar (m (σ N)) a)
          (fun N a b hab hb ↦ height_sub_mem (hγ _) hcstar.1 hab hb) lam (fun i j ↦ (hlim i j).comp hσt)
      refine ⟨fun N ↦ φ N + N₂, ?_⟩
      exact gnsplit_core hd cstar hcstar hk (fun k' hk' ↦ ih k' hk') K R (fun N ↦ γ (σ (φ N))) (fun N ↦ hγ _)
        (hγ0.comp (hσt.comp hφ.tendsto_atTop)) (fun N ↦ M (σ (φ N))) (fun N ↦ hM _) (fun N ↦ hRot _)
        (fun N ↦ m (σ (φ N))) (fun N ↦ n (σ (φ N))) (fun N i ↦ hn _ _) (fun N i ↦ hϱ _ _) (fun N ↦ μ (σ (φ N)))
        (fun N ↦ hμ _) (fun N ↦ hdens _) (fun N ↦ r (σ (φ N))) (fun N ↦ hr0 _) (fun N i ↦ hr _ _) lam
        (fun i j ↦ (hlim i j).comp (hσt.comp hφ.tendsto_atTop)) (fun N ↦ hσ1 _) lp lm near ip jp lstar c1 c3 c4 c6 c7
        c8 c9 c10 c11 Ω₀ P₀ G₀ hG₀ T hT hT₂ Ω₁ P₁ Ξ hΞ f
  exact fun k _ ↦ key k

/-- **Lemma 9.2** (`l.gen.split`, `06:50-96`), with the binders of `tendsto_cells_translated` written out: for every
bounded continuous `f`, `E |π_U f - π f|² → 0`, where `π_U f` is the mean of `f` of the cell matrices of the points
`U + r_i`, and `π f` the mean of `f` of the edge products of the tree. -/
theorem gnsplit_main (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (k : ℕ) (hk : 1 ≤ k)
    (K R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m : ℕ → ℤ) (n : ℕ → Fin k → ℤ)
    (hn : ∀ N i, n N i ≤ m N - 2)
    (hϱ : ∀ N i, molecularRatio (M N).nu (γ N) cstar (n N i + 2) ≤ R)
    (μ : ℕ → Measure (Vec d)) (hμ : ∀ N, IsProbabilityMeasure (μ N))
    (hdens : ∀ N, μ N ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * (m N - 2)))) •
      volume.restrict (cube 0 (m N - 2)))
    (r : ℕ → Fin k → Vec d) (hr0 : ∀ N, r N ⟨0, hk⟩ = 0)
    (hr : ∀ N i, ∀ᵐ u ∂μ N, u + r N i ∈ cube 0 (m N - 2)) (lam : Fin k → Fin k → ℝ)
    (hlim : ∀ i j, Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N)
      (pairScale (m N) (r N i) (r N j) (n N i) (n N j))) atTop (𝓝 (lam i j))) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (T : MatrixChaos.RootedMetricTree k), T.height = (fun i ↦ lam i i) →
      T.branchHeight = lam →
    ∀ (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Ξ : Sym2 T.V → Ω₁ → Mat d),
      MatrixChaos.IsEdgeFamily T P₁ Ξ P₀ (MatrixChaos.brownianSL hG₀) →
    ∀ f : (Fin k → Mat d) →ᵇ ℝ,
      Tendsto (fun N ↦ ∫ u, (∫ ω, f (gnsplitB (M N) (m N) (n N) (r N) u ω) ∂(M N).P.toMeasure -
        ∫ ω, f (fun i ↦ T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i)) ∂P₁) ^ 2 ∂μ N) atTop (𝓝 0) :=
  gnsplit_L2 d cstar k hk hd hcstar hk K R γ hγ hγ0 M hM hRot m n hn hϱ μ hμ hdens r hr0 hr lam hlim

end IntermittentField
