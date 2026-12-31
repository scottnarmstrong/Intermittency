module

public import MatrixChaos.Frozen.Defs.IsSepChaosLimit
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.matPairing
public import MatrixChaos.Frozen.Defs.tensorC
public import Mathlib.Probability.IdentDistrib
import MatrixChaos.Comparisons.Skew.Positivity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # The separable chaos is not equal in law to any object without skew pairings

Source: *Matrix multiplicative chaos*, Theorem 5.4(iii), proof at
`sections/11-pf-comparisons.tex:49`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos.Comparisons

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- If the random variables `Y Φ` vanish on all skew tests `Φ = φ J`, then some pairing of the
limit `M` of the separable chaos has a law different from that of `Y Φ`. -/
theorem exists_not_identDistrib_of_skew_eq_zero (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) {φ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK2 k₀ 1 φ₀) (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (hM : IsSepChaosLimit hX β M) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    (Y : (Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) → Ω' → ℝ)
    (hY : ∀ (φ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
      (J : Matrix (Fin d) (Fin d) ℝ), Jᵀ = -J → ∀ ω', Y (fun i j => J i j • φ) ω' = 0) :
    ∃ Φ : Fin d → Fin d →
        TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      ¬ IdentDistrib (fun ω => matPairing Φ (M ω)) (Y Φ) P P' := by
  let i₀ : Fin d := ⟨0, by lia⟩
  let i₁ : Fin d := ⟨1, by lia⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  let J : Matrix (Fin d) (Fin d) ℝ := single i₀ i₁ 1 - single i₁ i₀ 1
  have hJ : Jᵀ = -J := by
    simp only [J, transpose_sub, transpose_single, neg_sub]
  have hJ0 : J ≠ 0 := fun h => by
    simpa [J, single_apply, h01, h01.symm] using congrFun (congrFun h i₀) i₁
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ :=
    ⟨b, b.contDiff, b.hasCompactSupport, Set.subset_univ _⟩
  have hφ : φ ≠ 0 := fun h => by
    have h1 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    have h0 : b 0 = 0 := DFunLike.congr_fun h (0 : EuclideanSpace ℝ (Fin d))
    exact one_ne_zero (h1.symm.trans h0)
  have hpos := (integral_sq_matPairing_skew_pos hd hS hΩ hne hk₀ hX hβ hM hJ hJ0 φ
    (fun _ => b.nonneg) hφ).2
  refine ⟨fun i j => J i j • φ, fun h => hpos.ne' ?_⟩
  refine (h.comp (u := fun r : ℝ => r ^ 2) (by fun_prop)).integral_eq.trans ?_
  simp [hY φ J hJ]

end MatrixChaos.Comparisons
