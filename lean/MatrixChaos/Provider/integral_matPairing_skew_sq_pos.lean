module

public import MatrixChaos.Frozen.Defs.IsSepChaosLimit
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.matPairing
public import MatrixChaos.Frozen.Defs.tensorC
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Comparisons.Skew.Positivity

/-! Proof of `MatrixChaos.integral_matPairing_skew_sq_pos`: Theorem 5.4(i): `E[⟨φ J, M⟩²] > 0` for every nonzero
`J ∈ so(d)` and nonzero nonnegative test function `φ`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 5.4(i): in the setting of Definition 4.2 with (K2) (and `κ₀ = 1`), `β ≠ 0` and
`0 < α_β < d` (the case `σ_Ω² = 0` included), for the limit `M` of Theorem 4.4,
`E[⟨φ J, M⟩²] > 0` for every nonzero `J ∈ so(d)` and every nonnegative `φ ∈ C_c^∞(ℝ^d)` which is not
zero. -/
theorem integral_matPairing_skew_sq_pos (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) {φ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK2 k₀ 1 φ₀) (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (_hα0 : 0 < β ^ 2 * tensorC σS2 σΩ2) (_hα : β ^ 2 * tensorC σS2 σΩ2 < d)
    {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (hM : IsSepChaosLimit hX β M) {J : Matrix (Fin d) (Fin d) ℝ} (hJ : Jᵀ = -J) (hJ0 : J ≠ 0)
    (φ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ : φ ≠ 0) :
    Integrable (fun ω => matPairing (fun i j => J i j • φ) (M ω) ^ 2) P ∧
      0 < ∫ ω, matPairing (fun i j => J i j • φ) (M ω) ^ 2 ∂P := by
  exact Comparisons.integral_sq_matPairing_skew_pos hd hS hΩ hne hk₀ hX hβ hM hJ hJ0 φ hφ0 hφ

end MatrixChaos.Provider
