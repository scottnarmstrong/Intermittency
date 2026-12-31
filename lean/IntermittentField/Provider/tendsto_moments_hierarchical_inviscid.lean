module

public import IntermittentField.Frozen.tendsto_cells_hierarchical_inviscid
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.SamplingTree_IsSamplingLaw
public import IntermittentField.Frozen.Defs.SamplingTree_buffer
public import IntermittentField.Frozen.Defs.height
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

/-! # Proof of `IntermittentField.tendsto_moments_hierarchical_inviscid` (Corollary 3.8(a), `ν = 0`)

As for `tendsto_moments_translated_inviscid`, from `tendsto_cells_hierarchical_inviscid` (Theorem 3.6(b) at
`ν = 0`, polynomial-growth clause) and `integral_mom_treeY`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

open Classical in
theorem tendsto_moments_hierarchical_inviscid (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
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
    (π : ℕ → PMF (Fin V → Fin d → ℤ)) (hπ : ∀ N, (S N).IsSamplingLaw (π N))
    (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    haveI : NeZero d := ⟨by omega⟩
    let lam₂ : Fin V → Fin V → ℝ := fun v w ↦
      ⨆ u : {u : Fin V // (∃ k : ℕ, (S 0).parent^[k] v = u) ∧ ∃ k : ℕ, (S 0).parent^[k] w = u},
        lam u
    ∀ T : MatrixChaos.RootedMetricTree V, T.height = lam → T.branchHeight = lam₂ →
    ∀ p q : Fin V → ℝ, (∀ v, 0 ≤ p v) → (∀ v, 0 ≤ q v) →
      Tendsto (fun N ↦ ∫⁻ c, ∫⁻ ω, ENNReal.ofReal (∏ v, Book.Ch02.vecNorm (matVecMul
          (inviscidCellMatrix (S N).outer (latticePt ((S N).scale v) (c v)) ((S N).scale v) ω)
            e) ^ p v)
          ∂(M N).P.toMeasure ∂(π N).toMeasure) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (∑ᶠ E ∈ T.G.edgeSet, T.len E *
          growthExponent d (∑ v, if T.Prec E (T.mark v) then p v else 0))))) ∧
      Tendsto (fun N ↦ ∫⁻ c, ∫⁻ ω, ENNReal.ofReal (∏ v, vecDot e (matVecMul
          (((volume (cube (latticePt ((S N).scale v) (c v)) ((S N).scale v))).toReal)⁻¹ •
            Mγ N ω (cube (latticePt ((S N).scale v) (c v)) ((S N).scale v))) e) ^ q v)
          ∂(M N).P.toMeasure ∂(π N).toMeasure) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (2 * MatrixChaos.bK d 1 * ∑ᶠ E ∈ T.G.edgeSet, T.len E *
          ((∑ v, if T.Prec E (T.mark v) then q v else 0) *
            ((∑ v, if T.Prec E (T.mark v) then q v else 0) - 1)))))) := by
  have : NeZero d := ⟨by omega⟩
  intro lam₂ T hTh hTb p q hp hq
  obtain ⟨-, H⟩ := IntermittentField.tendsto_cells_hierarchical_inviscid d hd cstar hcstar V Kb γ hγ hγ0
    M hM hRot S hroot hpar hrule hbuf Mγ hMγ lam hlim π hπ
  obtain ⟨Ω₀, _, P₀, G₀, hP₀, hG₀⟩ := MatrixChaos.exists_isSlBrownian (d := d) hd
    (σS2 := 1 / 2) (σΩ2 := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Ω₁, _, P₁, Ξ, hP₁, hΞ⟩ := MatrixChaos.exists_isEdgeFamily T (MatrixChaos.brownianSL hG₀)
  obtain ⟨-, -, H3, -⟩ := H Ω₀ P₀ G₀ hG₀ T hTh hTb Ω₁ P₁ Ξ hΞ
  obtain ⟨h1, h2⟩ := Corollaries.Moments.tendsto_moments_of_poly (fun N ↦ (π N).toMeasure)
    (fun N ↦ (M N).P.toMeasure) P₁ _ _ (fun g hc hgr ↦ H3 g hc hgr) e p q hp hq
  obtain ⟨i1, i2⟩ := Corollaries.Moments.integral_mom_treeY hd hG₀ T hΞ e he (L := lam) hTh p q
  rw [← i1, ← i2]
  exact ⟨h1, h2⟩

end

end IntermittentField.Provider
