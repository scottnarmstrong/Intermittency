module

public import MatrixChaos.Frozen.Defs.IsSepChaosLimit
public import MatrixChaos.Frozen.Defs.matPairing
public import MatrixChaos.Frozen.Defs.tensorC
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.testMatrix
import MatrixChaos.Common.RandDist.PairingLimit

/-! # `L²` convergence of the pairings of the separable chaos

`sections/11-pf-comparisons.tex:11`: for `Φ ∈ C_c^∞(ℝ^d; ℝ^{d×d})`, `⟨Φ, M_t⟩ → ⟨Φ, M⟩` in `L²(P)`, by
`IsSepChaosLimit` with `χ = 1` on the support of `Φ` (`enorm_le_sobolevNegNorm` and the admissible order
`s = β² c(𝖢)/2 + 1`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Comparisons

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- `⟨Φ, M_t⟩ → ⟨Φ, M⟩` in `L²(P)` for every matrix test function `Φ`. -/
theorem tendsto_eLpNorm_funPairing_sub_matPairing {σS2 σΩ2 : ℝ}
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ}
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E')
    {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (hM : IsSepChaosLimit hX β M)
    (Φ : Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    Tendsto (fun t : ℝ≥0 => eLpNorm
      (fun ω => funPairing (testMatrix Φ) (E' t ω) - matPairing Φ (M ω)) 2 P) atTop (𝓝 0) :=
  RandDist.tendsto_eLpNorm_funPairing_sub_matPairing_of_sobolev hE'.1 hM.1
    (fun χ s hs => hM.2 E' hE' χ s hs) Φ

end MatrixChaos.Comparisons
