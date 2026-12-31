module

import MatrixChaos.Provider.exists_tendsto_matPairing_triadicE
public import MatrixChaos.Frozen.Defs.IsRandomDistribution
public import MatrixChaos.Frozen.Defs.IsTriadicNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.alphaDisc
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.mBeta
public import MatrixChaos.Frozen.Defs.matPairing
public import MatrixChaos.Frozen.Defs.testMatrix
public import MatrixChaos.Frozen.Defs.triadicE

/-! # `exists_tendsto_matPairing_triadicE`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:455`.

A non-vacuity theorem, not a statement of the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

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
            atTop (𝓝 0) :=
  by exact MatrixChaos.Provider.exists_tendsto_matPairing_triadicE hd hk₀ hX hXm hm hα

end MatrixChaos
