module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.pairScale
public import MatrixChaos.Frozen.Defs.RootedMetricTree_Prec
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.bK
public import IntermittentField.Frozen.Defs.cellOf
import IntermittentField.Corollaries.Moments.Lim
import IntermittentField.Corollaries.Moments.Tree
import MatrixChaos.Frozen.exists_isEdgeFamily
import MatrixChaos.Frozen.exists_isSlBrownian
import IntermittentField.Frozen.tendsto_cells_translated

/-! # Proof of `IntermittentField.tendsto_moments_translated`

Corollary 3.8(a) for the translated cells at `ν > 0` (`sections/06-genealogy.tex:131`): the functions
`∏ |B_i e|^{p_i}` and `∏ (e · Y_i e)^{q_i}` are continuous of polynomial growth, so by Theorem 3.6(a) their
expectations converge to those of the limit family, which `integral_prod_norm_rpow_brownianSL_tree` computes.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

open IntermittentField.Corollaries.Moments

noncomputable section

open Classical in
theorem tendsto_moments_translated (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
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
      (pairScale (m N) (r N i) (r N j) (n N i) (n N j))) atTop (𝓝 (lam i j)))
    (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ T : MatrixChaos.RootedMetricTree k, T.height = (fun i ↦ lam i i) → T.branchHeight = lam →
    ∀ p q : Fin k → ℝ, (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) →
      Tendsto (fun N ↦ ∫⁻ u, ∫⁻ ω, ENNReal.ofReal (∏ i, Book.Ch02.vecNorm (matVecMul
          (cubeMatrix (M N).nu_pos (m N) 0
            (cube (latticePt (n N i) (cellOf (n N i) (u + r N i))) (n N i)) ω) e) ^ p i)
          ∂(M N).P.toMeasure ∂μ N) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (∑ᶠ E ∈ T.G.edgeSet, T.len E *
          growthExponent d (∑ i, if T.Prec E (T.mark i) then p i else 0))))) ∧
      Tendsto (fun N ↦ ∫⁻ u, ∫⁻ ω, ENNReal.ofReal (∏ i, vecDot e (matVecMul
          (energyTensor (M N) (m N)
            (cube (latticePt (n N i) (cellOf (n N i) (u + r N i))) (n N i)) ω) e) ^ q i)
          ∂(M N).P.toMeasure ∂μ N) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (2 * MatrixChaos.bK d 1 * ∑ᶠ E ∈ T.G.edgeSet, T.len E *
          ((∑ i, if T.Prec E (T.mark i) then q i else 0) *
            ((∑ i, if T.Prec E (T.mark i) then q i else 0) - 1)))))) := by
  have : NeZero d := ⟨by omega⟩
  intro T hTh hTb p q hp hq
  have := hμ
  have H := IntermittentField.tendsto_cells_translated d hd cstar hcstar k hk K R γ hγ hγ0 M hM hRot m n hn hϱ μ hμ
      hdens r hr0 hr lam hlim
  obtain ⟨-, H⟩ := H
  obtain ⟨Ω₀, _, P₀, G₀, hP₀, hG₀⟩ := MatrixChaos.exists_isSlBrownian (d := d) hd
    (σS2 := 1 / 2) (σΩ2 := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Ω₁, _, P₁, Ξ, hP₁, hΞ⟩ := MatrixChaos.exists_isEdgeFamily T (MatrixChaos.brownianSL hG₀)
  obtain ⟨-, -, H3, -⟩ := H Ω₀ P₀ G₀ hG₀ T hTh hTb Ω₁ P₁ Ξ hΞ
  obtain ⟨h1, h2⟩ := tendsto_moments_of_poly μ (fun N ↦ (M N).P.toMeasure) P₁ _ _
    (fun g hc hgr ↦ H3 g hc hgr) e p q hp hq
  obtain ⟨i1, i2⟩ := integral_mom_treeY hd hG₀ T hΞ e he (L := fun i ↦ lam i i) hTh p q
  rw [← i1, ← i2]
  exact ⟨h1, h2⟩

end

end IntermittentField.Provider
