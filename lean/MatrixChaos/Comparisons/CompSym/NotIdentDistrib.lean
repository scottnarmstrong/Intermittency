module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompLimit
public import MatrixChaos.Frozen.Defs.matPairing
public import Mathlib.Probability.IdentDistrib
import MatrixChaos.Frozen.exists_measure_matPairing_skew_compLimit_ne_zero_pos

/-! # The composition chaos is not equal in law to any object without skew pairings

Source: *Matrix multiplicative chaos*, Theorem 5.4(iii) (`sections/01-statements.tex:516`, proof at
`sections/11-pf-comparisons.tex:48`). If the random variables `Y Φ` vanish on all skew tests
`Φ = ζ J`, then by `exists_measure_matPairing_skew_compLimit_ne_zero_pos` some pairing of `M^comp`
has a law different from that of `Y Φ`. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos.Comparisons

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- If the random variables `Y Φ` vanish on all skew tests `Φ = ζ J`, then some pairing of the
composition chaos `M^comp` has a law different from that of `Y Φ`. -/
theorem exists_not_identDistrib_compLimit_of_skew_eq_zero (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) {γ : ℝ} (hγ : 0 < γ)
    (hφ : IsCompFlow P W (fun _ => γ) φ)
    {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤} (hM : IsCompLimit P φ M)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    (Y : (Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) → Ω' → ℝ)
    (hY : ∀ (ζ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
      (J : Matrix (Fin d) (Fin d) ℝ), Jᵀ = -J → ∀ ω', Y (fun i j => J i j • ζ) ω' = 0) :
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
  obtain ⟨ζ, hζ⟩ := MatrixChaos.exists_measure_matPairing_skew_compLimit_ne_zero_pos
    hd hQ hW hγ hφ hM hJ hJ0
  refine ⟨fun i j => J i j • ζ, fun h => hζ.ne' ?_⟩
  have := h.measure_mem_eq (measurableSet_singleton (0 : ℝ)).compl
  rw [show Y (fun i j => J i j • ζ) = fun _ => 0 from funext (hY ζ J hJ)] at this
  have e : (fun _ : Ω' => (0 : ℝ)) ⁻¹' ({0} : Set ℝ)ᶜ = ∅ := by ext; simp
  rw [e, measure_empty] at this
  exact this

end MatrixChaos.Comparisons
