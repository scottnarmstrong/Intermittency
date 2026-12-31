module

public import IntermittentField.Frozen.tendsto_cells_translated_inviscid
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.pairScale
public import MatrixChaos.Frozen.Defs.RootedMetricTree_Prec
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.bK
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
import IntermittentField.Corollaries.Moments.Lim
import IntermittentField.Corollaries.Moments.Tree
import MatrixChaos.Frozen.exists_isEdgeFamily
import MatrixChaos.Frozen.exists_isSlBrownian

/-! # Proof of `IntermittentField.tendsto_moments_translated_inviscid` (Corollary 3.8(a), `ν = 0`)

Proof (`09-zero.tex:6`, `06-genealogy.tex:131`): `tendsto_cells_translated_inviscid` (Theorem 3.6(a) at
`ν = 0`) gives the convergence of the expectations of continuous functions of polynomial growth of the cell
tuples; `∏ |B_i e|^{p_i}` and `∏ (e · Y_i e)^{q_i}` are such functions, and `integral_mom_treeY` computes the
moments of the limit family. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

open Classical in
theorem tendsto_moments_translated_inviscid (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (k : ℕ) (hk : 1 ≤ k) (K : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m : ℕ → ℤ) (n : ℕ → Fin k → ℤ)
    (hn : ∀ N i, n N i ≤ m N - 2)
    (μ : ℕ → Measure (Vec d)) (hμ : ∀ N, IsProbabilityMeasure (μ N))
    (hdens : ∀ N, μ N ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * (m N - 2)))) •
      volume.restrict (cube 0 (m N - 2)))
    (r : ℕ → Fin k → Vec d) (hr0 : ∀ N, r N ⟨0, hk⟩ = 0)
    (hr : ∀ N i, ∀ᵐ u ∂μ N, u + r N i ∈ cube 0 (m N - 2))
    (Mγ : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (hMγ : ∀ᶠ N in atTop, IsEnergyMeasure (M N) (m N) (Mγ N))
    (lam : Fin k → Fin k → ℝ)
    (hlim : ∀ i j, Tendsto (fun N ↦ height 0 (γ N) cstar (m N)
      (pairScale (m N) (r N i) (r N j) (n N i) (n N j))) atTop (𝓝 (lam i j)))
    (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ T : MatrixChaos.RootedMetricTree k, T.height = (fun i ↦ lam i i) → T.branchHeight = lam →
    ∀ p q : Fin k → ℝ, (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) →
      Tendsto (fun N ↦ ∫⁻ u, ∫⁻ ω, ENNReal.ofReal (∏ i, Book.Ch02.vecNorm (matVecMul
          (inviscidCellMatrix (m N) (latticePt (n N i) (cellOf (n N i) (u + r N i))) (n N i) ω)
            e) ^ p i)
          ∂(M N).P.toMeasure ∂μ N) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (∑ᶠ E ∈ T.G.edgeSet, T.len E *
          growthExponent d (∑ i, if T.Prec E (T.mark i) then p i else 0))))) ∧
      Tendsto (fun N ↦ ∫⁻ u, ∫⁻ ω, ENNReal.ofReal (∏ i, vecDot e (matVecMul
          (((volume (cube (latticePt (n N i) (cellOf (n N i) (u + r N i))) (n N i))).toReal)⁻¹ •
            Mγ N ω (cube (latticePt (n N i) (cellOf (n N i) (u + r N i))) (n N i))) e) ^ q i)
          ∂(M N).P.toMeasure ∂μ N) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (2 * MatrixChaos.bK d 1 * ∑ᶠ E ∈ T.G.edgeSet, T.len E *
          ((∑ i, if T.Prec E (T.mark i) then q i else 0) *
            ((∑ i, if T.Prec E (T.mark i) then q i else 0) - 1)))))) := by
  have : NeZero d := ⟨by omega⟩
  intro T hTh hTb p q hp hq
  have := hμ
  obtain ⟨-, H⟩ := IntermittentField.tendsto_cells_translated_inviscid d hd cstar hcstar k hk K γ hγ hγ0
    M hM hRot m n hn μ hμ hdens r hr0 hr Mγ hMγ lam hlim
  obtain ⟨Ω₀, _, P₀, G₀, hP₀, hG₀⟩ := MatrixChaos.exists_isSlBrownian (d := d) hd
    (σS2 := 1 / 2) (σΩ2 := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Ω₁, _, P₁, Ξ, hP₁, hΞ⟩ := MatrixChaos.exists_isEdgeFamily T (MatrixChaos.brownianSL hG₀)
  obtain ⟨-, -, H3, -⟩ := H Ω₀ P₀ G₀ hG₀ T hTh hTb Ω₁ P₁ Ξ hΞ
  obtain ⟨h1, h2⟩ := Corollaries.Moments.tendsto_moments_of_poly μ (fun N ↦ (M N).P.toMeasure) P₁ _ _
    (fun g hc hgr ↦ H3 g hc hgr) e p q hp hq
  obtain ⟨i1, i2⟩ := Corollaries.Moments.integral_mom_treeY hd hG₀ T hΞ e he (L := fun i ↦ lam i i) hTh p q
  rw [← i1, ← i2]
  exact ⟨h1, h2⟩

end

end IntermittentField.Provider
