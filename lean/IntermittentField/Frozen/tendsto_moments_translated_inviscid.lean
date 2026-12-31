module

import IntermittentField.Provider.tendsto_moments_translated_inviscid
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

/-! # `tendsto_moments_translated_inviscid`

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
/-- Corollary 3.8(a) at `ν = 0`, under the hypotheses of Theorem 3.6(a): the tree moments
(`e.moments.tree`), for real `p_i, q_i ≥ 0`, with `p(E), q(E)` as in Proposition 2.6(3)
(`0^0 = 1` is `Real.rpow`'s). -/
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
            ((∑ i, if T.Prec E (T.mark i) then q i else 0) - 1)))))) :=
  by exact IntermittentField.Provider.tendsto_moments_translated_inviscid d hd cstar hcstar k hk K γ hγ hγ0 M hM hRot m n hn μ hμ hdens r hr0 hr Mγ hMγ lam hlim e he

end

end IntermittentField
