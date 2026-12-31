module

public import MatrixChaos.Frozen.Defs.IsRandomDistribution
public import MatrixChaos.Frozen.Defs.IsTriadicNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.alphaDisc
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.mBeta
public import MatrixChaos.Frozen.Defs.matPairing
public import MatrixChaos.Frozen.Defs.testMatrix
public import MatrixChaos.Frozen.Defs.triadicE
import MatrixChaos.Comparisons.CompDisc.Pairing
import MatrixChaos.Common.RandDist.PairingLimit
import MatrixChaos.Frozen.exists_tendsto_sobolevNegNorm_triadicM
import MatrixChaos.Triadic.Mart.Field

/-! Proof of `MatrixChaos.exists_tendsto_matPairing_triadicE`: the `H^{-s}` convergence of
`exists_tendsto_sobolevNegNorm_triadicM` with a cutoff `χ = 1` on the support of `Φ` gives
`⟨Φ, M_N^disc⟩ → ⟨Φ, M^disc⟩` in `L²(P)` (`sections/11-pf-comparisons.tex:13`, the pairing with `Φ`
is bounded by the `H^{-s}` norm). -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

/-- Non-vacuity of the hypothesis on `M^disc` in `exists_not_identDistrib_triadic_compChaos` and
its radius version (not a statement of the paper; Proposition 4.10(i), `01-statements.tex:455`,
through the `H^{-s}` convergence with `χ = 1` on the support of `Φ`): if `m_β ≠ 0` and
`α_β^disc < d`, there is a random distribution `M^disc` with `⟨Φ, M_N^disc⟩ → ⟨Φ, M^disc⟩` in
`L²(P)` for every `Φ`. -/
theorem exists_tendsto_matPairing_triadicE (hd : 2 ≤ d) {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK1 k₀) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hX : IsTriadicNoise P X (1 / 2) (1 / 2) k₀) (hXm : ∀ k, Measurable (Function.uncurry (X k)))
    {β : ℝ} (hm : mBeta P X β ≠ 0) (hα : alphaDisc P X β < d) :
    ∃ Md : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
        (Matrix (Fin d) (Fin d) ℝ) ⊤,
      IsRandomDistribution Md ∧
      ∀ Φ : Fin d → Fin d →
          TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
        MemLp (fun ω => matPairing Φ (Md ω)) 2 P ∧
          Tendsto (fun N : ℕ => eLpNorm (fun ω =>
            funPairing (testMatrix Φ) (triadicE P X β N ω) - matPairing Φ (Md ω)) 2 P)
            atTop (𝓝 0) := by
  obtain ⟨M, hM, hconv⟩ := MatrixChaos.exists_tendsto_sobolevNegNorm_triadicM hd
    (σS2 := 1 / 2) (σΩ2 := 1 / 2) (by norm_num) (by norm_num) (by norm_num) β hk₀ hX hXm hm hα
  refine ⟨M, hM, fun Φ => ?_⟩
  have hlim := RandDist.tendsto_eLpNorm_funPairing_sub_matPairing_of_sobolev
    (P := P) (F := triadicE P X β) (s₀ := alphaDisc P X β / 2)
    (Triadic.measurable_triadicE hXm) hM hconv Φ
  refine ⟨?_, hlim⟩
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  have hdiff : MemLp (fun ω => funPairing (testMatrix Φ) (triadicE P X β N ω) - matPairing Φ (M ω))
      2 P :=
    (show _ < (1 : ℝ≥0∞) from hN).trans ENNReal.one_lt_top
  have := (CompDisc.memLp_funPairing_triadicE hX hXm hm N Φ).sub hdiff
  convert this using 1
  ext ω
  simp

end MatrixChaos.Provider
