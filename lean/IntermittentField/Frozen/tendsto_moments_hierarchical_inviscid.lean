module

import IntermittentField.Provider.tendsto_moments_hierarchical_inviscid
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

/-! # `tendsto_moments_hierarchical_inviscid`

Source: *The intermittent field*, `sections/01-statements.tex:320-339`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

open Classical in
/-- Corollary 3.8(a) at `ν = 0`, under the hypotheses of Theorem 3.6(b). -/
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
            ((∑ v, if T.Prec E (T.mark v) then q v else 0) - 1)))))) :=
  by exact IntermittentField.Provider.tendsto_moments_hierarchical_inviscid d hd cstar hcstar V Kb γ hγ hγ0 M hM hRot S hroot hpar hrule hbuf Mγ hMγ lam hlim π hπ e he

end

end IntermittentField
