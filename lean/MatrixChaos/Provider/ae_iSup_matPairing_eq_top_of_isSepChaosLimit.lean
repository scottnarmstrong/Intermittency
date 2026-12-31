module

public import MatrixChaos.Frozen.Defs.testMatrix
public import MatrixChaos.Frozen.Defs.IsSepChaosLimit
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.matPairing
public import MatrixChaos.Frozen.Defs.tensorC
import MatrixChaos.Separable.Radon2.Tail

/-! Proof of `MatrixChaos.ae_iSup_matPairing_eq_top_of_isSepChaosLimit`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 4.4(iii), (e.sep.radon): assume (K2) (with `κ₀ = 1`), `β ≠ 0` and `α_β < d`. Almost
surely, for every nonempty open set `U` there is a compact `K ⊆ U` with
`sup {|⟨Ψ, M⟩| : Ψ ∈ C_c^∞(U; ℝ^{d×d}), supp Ψ ⊆ K, sup_x |Ψ(x)|_F ≤ 1} = ∞`: `M` is a Radon
measure with values in the matrices on no nonempty open set. -/
theorem ae_iSup_matPairing_eq_top_of_isSepChaosLimit (hd : 2 ≤ d) (hS : 0 ≤ σS2)
    (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK2 k₀ 1 φ) (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (hα : β ^ 2 * tensorC σS2 σΩ2 < d)
    {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (hM : IsSepChaosLimit hX β M) :
    ∀ᵐ ω ∂P, ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → U.Nonempty →
      ∃ K, K ⊆ U ∧ IsCompact K ∧
        (⨆ (Ψ : Fin d → Fin d →
            TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
          (_ : (∀ i j, tsupport (Ψ i j) ⊆ K) ∧ ∀ x, frobNorm (testMatrix Ψ x) ≤ 1),
          ‖matPairing Ψ (M ω)‖ₑ) = ⊤ := by
  filter_upwards [Separable.ae_radonVariation_all_open hd hS hΩ hne hk₀ hX hβ hα hM]
    with ω hω U hU hUn
  obtain ⟨K, hKU, hK, hV⟩ := hω U hU hUn
  exact ⟨K, hKU, hK, by simpa only [Separable.radonVariation, Separable.radonUnitTests,
    iSup_subtype] using hV⟩

end MatrixChaos.Provider
