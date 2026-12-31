module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.eulerProduct
public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.jacobian
import MatrixChaos.Composition.Double.Coupling3.General

/-! Proof of `MatrixChaos.integral_frobNorm_compE_sub_le` (Theorem 3.6(i),
`sections/07-pf-composition.tex:60-69`): the uniform bound for the backward Euler schemes
(`IsCompNoise.integral_frobNorm_jacobian_compEulerBack_sub_le_uniform`) is passed to the limit `N = 2ⁿ → ∞`,
where the transposed Jacobians of the schemes converge in `L²` to `compE` (`tendsto_compEulerBack`;
`integral_frobNorm_compE_sub_le_of_riemann`) and the Euler products to `N`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

theorem integral_frobNorm_compE_sub_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (Λ : ℝ) :
    ∃ C : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), IsCompNoise P W Q →
      ∀ γ : ℝ, 0 < γ →
      ∀ φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        IsCompFlow P W (fun _ => γ) φ →
      ∀ (x : EuclideanSpace ℝ (Fin d)) (u : ℝ≥0), (u : ℝ) ≤ Λ / γ →
      ∀ N : Ω → Matrix (Fin d) (Fin d) ℝ,
        TendstoInL2 P (fun n : ℕ => eulerProduct
          (fun r ω => (jacobian (fun y => (W r ω y : Fin d → ℝ)) x)ᵀ) (Real.sqrt γ) u (2 ^ n))
          atTop N →
        Integrable (fun ω => frobNorm (compE φ 0 u ω x - N ω) ^ 2) P ∧
          ∫ ω, frobNorm (compE φ 0 u ω x - N ω) ^ 2 ∂P ≤ C * γ := by
  obtain ⟨C, hC⟩ := integral_frobNorm_compE_sub_le_of_riemann hd hQ Λ
  refine ⟨C, fun {Ω} _ P _ W hW γ hγ φ hφ x u hu N hN =>
    hC P W hW γ hγ (fun _ => γ) continuous_const (fun _ => ⟨hγ.le, le_rfl⟩) φ hφ x u ?_ N hN⟩
  refine Eventually.of_forall fun n => ?_
  have hn : (((2 ^ n : ℕ) : ℝ)) ≠ 0 := by positivity
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ((2 ^ n : ℕ) : ℝ) * (γ * ((u : ℝ) / ((2 ^ n : ℕ) : ℝ))) = u * γ := by field_simp
    _ ≤ Λ := (le_div_iff₀ hγ).1 hu

end MatrixChaos.Provider
