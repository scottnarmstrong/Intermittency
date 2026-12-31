module

public import IntermittentField.Signed.Flux.Pairing
public import IntermittentField.Signed.Pairing.Limit
public import IntermittentField.Signed.Pairing.Dense
public import IntermittentField.Signed.Rep.Linear
import IntermittentField.Inviscid.Balance.Flux.Path

/-!
# `j_a` is the flux `ivbalFlux`

`sections/07-inviscid.tex:186-198`, `256-260`. On `ω ∈ Ω₂`, if `‖L⁰‖_{H^{-s₀}} < ⊤` and `‖L^{ν_n} − L⁰‖_{H^{-s₀}} → 0`
(the output of `sgconv_ae` at `s₀ = 3γ/4`), then for every admissible `ψ` the `H^{-s₀}`–`H^{s₀}` pairing of
`L⁰ = ⟨𝟙_D J⁰_0, ·⟩` with `g a ψ` (column `a` equal to `𝐤_0ᵗψ`) exists and is `ivbalFlux γ σ₀ ω e_a ψ`:
`sgpair_exists` gives a pairing `c₀`, `sgpair_tendsto` gives `⟨L^{ν_n}, g a ψ⟩ → c₀`, and
`⟨L^{ν_n}, g a ψ⟩ = ivbalPair n ψ` (`sgflux_funPairing_eq`) tends to the flux.
-/

public section

open MeasureTheory Homogenization Filter Topology SpontaneousStochasticity MatrixChaos
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- **`j_a` is the flux `ivbalFlux`** (07:186-198): on `Ω₂`, with the `H^{-s₀}` convergence `L^{ν_n} → L⁰`
(`sgconv_ae` at `s₀ = 3γ/4`), the pairing of `L⁰` with `g a ψ` exists and equals `ivbalFlux γ σ₀ ω e_a ψ` for every
admissible `ψ`. -/
theorem sgflux_isSobolevPairing (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32)
    (σ₀ : {v : ℝ // 0 < v}) {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀)
    (hfin : sobolevNegNorm (3 / 4 * M.gamma) (fun Φ ↦ signedGradientPairing ω (testMatrix Φ)) ≠ ⊤)
    (hconv : Tendsto (fun n : ℕ ↦ sobolevNegNorm (3 / 4 * M.gamma) (fun Φ ↦
      funPairing (testMatrix Φ) (sgfluxJ σ₀ ω n) - signedGradientPairing ω (testMatrix Φ))) atTop (𝓝 0))
    (a : Fin d) {ψ : EuclideanSpace ℝ (Fin d) → Vec d} (hψ : ivbalAdmissible M.gamma (sgfluxVec ψ)) :
    IsSobolevPairing (3 / 4 * M.gamma) (fun Φ ↦ signedGradientPairing ω (testMatrix Φ)) (sgfluxG ω a ψ)
      (ivbalFlux M.gamma σ₀ ω (Pi.single a 1) (sgfluxVec ψ)) := by
  have hs : 0 ≤ 3 / 4 * M.gamma := by linarith [hγ.1]
  have hg := sgfluxG_hasSobolevNormLE M hγ hω.1 a hψ
  have hgc := sgfluxG_hasCompactSupport ω a hψ.2.1
  obtain ⟨c₀, hc₀⟩ := sgpair_exists hs (sgrep_isLinearMap ω) hfin hgc hg
  have hc n := sgpair_funPairing hs hgc (fun i j ↦ sgflux_memLp_J M hγ σ₀ hω n i j) hg
  have hlim := sgpair_tendsto hs (fun n ↦ sgrep_isLinearMap_visc (ivbalNu σ₀ n).2 ω) (sgrep_isLinearMap ω) hconv
    (fun n ↦ hc n) hc₀
  simp only [sgflux_funPairing_eq M hγ σ₀ hω a hψ] at hlim
  have := tendsto_nhds_unique hlim ((ivbalFlux_spec M hγ σ₀ hω (Pi.single a 1) _).1 hψ)
  rwa [this] at hc₀

end IntermittentField
