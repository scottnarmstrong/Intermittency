module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.height
public import MatrixChaos.Frozen.Defs.RootedMetricTree_Prec
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.bK
public import IntermittentField.Frozen.Defs.SamplingTree_IsSamplingLaw
public import IntermittentField.Frozen.Defs.SamplingTree_buffer
import IntermittentField.Corollaries.Moments.Lim
import IntermittentField.Corollaries.Moments.Tree
import MatrixChaos.Frozen.exists_isEdgeFamily
import MatrixChaos.Frozen.exists_isSlBrownian
import IntermittentField.Frozen.tendsto_cells_hierarchical

/-! # Proof of `IntermittentField.tendsto_moments_hierarchical`

Corollary 3.8(a) for the hierarchical cells at `ν > 0` (`sections/06-genealogy.tex:131`): the argument of
`tendsto_moments_translated` with Theorem 3.6(b) and the sampling law `π N` in place of `μ N`.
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
theorem tendsto_moments_hierarchical (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (V : ℕ) (R : ℝ) (Kb : ℕ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (S : ℕ → SamplingTree d V)
    (hroot : ∀ N, (S N).root = (S 0).root) (hpar : ∀ N, (S N).parent = (S 0).parent)
    (hrule : ∀ N v, ((S N).addr v).isSome = ((S 0).addr v).isSome)
    (hbuf : ∀ N, (S N).buffer ≤ Kb)
    (hϱ : ∀ N v, molecularRatio (M N).nu (γ N) cstar ((S N).scale v + 2) ≤ R)
    (lam : Fin V → ℝ)
    (hlim : ∀ v, Tendsto (fun N ↦ height (M N).nu (γ N) cstar (S N).outer ((S N).scale v))
      atTop (𝓝 (lam v)))
    (π : ℕ → PMF (Fin V → Fin d → ℤ)) (hπ : ∀ N, (S N).IsSamplingLaw (π N))
    (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    haveI : NeZero d := ⟨by omega⟩
    let lam₂ : Fin V → Fin V → ℝ := fun v w ↦
      ⨆ u : {u : Fin V // (∃ k : ℕ, (S 0).parent^[k] v = u) ∧ ∃ k : ℕ, (S 0).parent^[k] w = u},
        lam u
    ∀ T : MatrixChaos.RootedMetricTree V, T.height = lam → T.branchHeight = lam₂ →
    ∀ p q : Fin V → ℝ, (∀ v, 0 ≤ p v) → (∀ v, 0 ≤ q v) →
      Tendsto (fun N ↦ ∫⁻ c, ∫⁻ ω, ENNReal.ofReal (∏ v, Book.Ch02.vecNorm (matVecMul
          (cubeMatrix (M N).nu_pos (S N).outer 0
            (cube (latticePt ((S N).scale v) (c v)) ((S N).scale v)) ω) e) ^ p v)
          ∂(M N).P.toMeasure ∂(π N).toMeasure) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (∑ᶠ E ∈ T.G.edgeSet, T.len E *
          growthExponent d (∑ v, if T.Prec E (T.mark v) then p v else 0))))) ∧
      Tendsto (fun N ↦ ∫⁻ c, ∫⁻ ω, ENNReal.ofReal (∏ v, vecDot e (matVecMul
          (energyTensor (M N) (S N).outer
            (cube (latticePt ((S N).scale v) (c v)) ((S N).scale v)) ω) e) ^ q v)
          ∂(M N).P.toMeasure ∂(π N).toMeasure) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (2 * MatrixChaos.bK d 1 * ∑ᶠ E ∈ T.G.edgeSet, T.len E *
          ((∑ v, if T.Prec E (T.mark v) then q v else 0) *
            ((∑ v, if T.Prec E (T.mark v) then q v else 0) - 1)))))) := by
  have : NeZero d := ⟨by omega⟩
  intro lam₂ T hTh hTb p q hp hq
  have H := IntermittentField.tendsto_cells_hierarchical d hd cstar hcstar V R Kb γ hγ hγ0 M hM hRot S hroot hpar
      hrule hbuf hϱ lam hlim π hπ
  obtain ⟨-, H⟩ := H
  obtain ⟨Ω₀, _, P₀, G₀, hP₀, hG₀⟩ := MatrixChaos.exists_isSlBrownian (d := d) hd
    (σS2 := 1 / 2) (σΩ2 := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Ω₁, _, P₁, Ξ, hP₁, hΞ⟩ := MatrixChaos.exists_isEdgeFamily T (MatrixChaos.brownianSL hG₀)
  obtain ⟨-, -, H3, -⟩ := H Ω₀ P₀ G₀ hG₀ T hTh hTb Ω₁ P₁ Ξ hΞ
  obtain ⟨h1, h2⟩ := tendsto_moments_of_poly (fun N ↦ (π N).toMeasure)
    (fun N ↦ (M N).P.toMeasure) P₁ _ _ (fun g hc hgr ↦ H3 g hc hgr) e p q hp hq
  obtain ⟨i1, i2⟩ := integral_mom_treeY hd hG₀ T hΞ e he (L := lam) hTh p q
  rw [← i1, ← i2]
  exact ⟨h1, h2⟩

end

end IntermittentField.Provider
