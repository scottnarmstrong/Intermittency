module

public import MatrixChaos.Frozen.Defs.IsSepChaosLimit
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.matPairing
public import MatrixChaos.Frozen.Defs.tensorC
import MatrixChaos.Separable.Radon2.Tail

/-! Proof of `MatrixChaos.ae_exists_matPairing_ne_zero_of_isSepChaosLimit`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 4.4(iii), last sentence: in the setting of Theorem 4.4(iii), almost surely `M` does
not vanish on any nonempty open set `U`: some `Ψ ∈ C_c^∞(U; ℝ^{d×d})` has `⟨Ψ, M⟩ ≠ 0`. -/
theorem ae_exists_matPairing_ne_zero_of_isSepChaosLimit (hd : 2 ≤ d) (hS : 0 ≤ σS2)
    (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK2 k₀ 1 φ) (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (hα : β ^ 2 * tensorC σS2 σΩ2 < d)
    {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (hM : IsSepChaosLimit hX β M) :
    ∀ᵐ ω ∂P, ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → U.Nonempty →
      ∃ Ψ : Fin d → Fin d →
          TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
        (∀ i j, tsupport (Ψ i j) ⊆ U) ∧ matPairing Ψ (M ω) ≠ 0 := by
  filter_upwards [Separable.ae_radonVariation_all_open hd hS hΩ hne hk₀ hX hβ hα hM]
    with ω hω U hU hUn
  obtain ⟨K, hKU, _, hV⟩ := hω U hU hUn
  by_contra! h
  have hzero (Ψ : Separable.radonUnitTests K) : matPairing Ψ.val (M ω) = 0 :=
    h Ψ.val fun i j => (Ψ.prop.1 i j).trans hKU
  have hle : Separable.radonVariation K (M ω) ≤ 0 := by
    refine iSup_le fun Ψ => ?_
    rw [hzero Ψ, enorm_zero]
  exact ENNReal.top_ne_zero (le_antisymm (hV ▸ hle) bot_le)

end MatrixChaos.Provider
