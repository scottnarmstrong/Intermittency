module

public import MatrixChaos.Composition.Double.Coupling2.Frobenius
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.TendstoInL2
import MatrixChaos.Composition.Double.Coupling3.Limit
import MatrixChaos.Composition.Double.Coupling3.Riemann
import MatrixChaos.Frozen.tendsto_compEulerBack

/-! # The coupling bound for `compE`, general intensity (`sections/07-pf-composition.tex:60-69`)

The uniform bound for the backward Euler schemes
(`IsCompNoise.integral_frobNorm_jacobian_compEulerBack_sub_le_gen_uniform`) passes to the limit
`N = 2ⁿ → ∞` (mesh `u / 2ⁿ ≤ 1` eventually): the transposed Jacobians of the schemes converge in
`L²` to `compE` (`tendsto_compEulerBack`, which needs `g` continuous), and the Euler products to
`N` by hypothesis. The Riemann-sum hypothesis is eventual; for continuous `g` it follows from
`∫₀ᵘ g ≤ Λ` at the price `Λ + 1` (`integral_frobNorm_compE_sub_le_gen`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology Finset
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- **Theorem 3.6(i), general intensity, eventual Riemann sums.** -/
theorem integral_frobNorm_compE_sub_le_of_riemann (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (Λ : ℝ) : ∃ C : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), IsCompNoise P W Q →
      ∀ γ : ℝ, 0 < γ → ∀ g : ℝ≥0 → ℝ, Continuous g → (∀ r, 0 ≤ g r ∧ g r ≤ γ) →
      ∀ φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        IsCompFlow P W g φ → ∀ (x : EuclideanSpace ℝ (Fin d)) (u : ℝ≥0),
      (∀ᶠ n : ℕ in atTop, ∑ j ∈ range (2 ^ n), g (j * u / (2 ^ n : ℕ)) * ((u : ℝ) / (2 ^ n : ℕ)) ≤ Λ) →
      ∀ N : Ω → Matrix (Fin d) (Fin d) ℝ,
        TendstoInL2 P (fun (n : ℕ) (ω : Ω) => ((List.range (2 ^ n)).reverse.map fun j : ℕ =>
          1 + Real.sqrt (g ((j : ℝ≥0) * u / (2 ^ n : ℕ))) •
            meshIncrement (fun r ω => (jacobian (fun y => (W r ω y : Fin d → ℝ)) x)ᵀ) u (2 ^ n) j ω).prod)
          atTop N →
        Integrable (fun ω => frobNorm (compE φ 0 u ω x - N ω) ^ 2) P ∧
          ∫ ω, frobNorm (compE φ 0 u ω x - N ω) ^ 2 ∂P ≤ C * γ := by
  obtain ⟨C, hC⟩ := IsCompNoise.integral_frobNorm_jacobian_compEulerBack_sub_le_gen_uniform hd hQ Λ
  refine ⟨C, fun {Ω} _ P _ W hW γ hγ g hgc hg φ hφ x u hΛ N hN => ?_⟩
  have hJ := (MatrixChaos.tendsto_compEulerBack hd hQ hW hgc hφ (s := 0) (t := u)
    (zero_le (a := u)) x).2
  have hev : ∀ᶠ n : ℕ in atTop, (u : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_ge_atTop
      (u : ℝ)] with n hn
    simpa using hn
  refine integral_frobNorm_sub_le_of_tendstoInL2 hJ hN ?_
  filter_upwards [hev, hΛ] with n hn hn'
  exact (hC P W hW u γ hγ g hg (2 ^ n) (by positivity) hn hn' x).2


/-- **Theorem 3.6(i), general continuous intensity `g ≤ γ` with `∫₀ᵘ g ≤ Λ`.** -/
theorem integral_frobNorm_compE_sub_le_gen (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (Λ : ℝ) :
    ∃ C : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), IsCompNoise P W Q →
      ∀ γ : ℝ, 0 < γ → ∀ g : ℝ≥0 → ℝ, Continuous g → (∀ r, 0 ≤ g r ∧ g r ≤ γ) →
      ∀ φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        IsCompFlow P W g φ → ∀ (x : EuclideanSpace ℝ (Fin d)) (u : ℝ≥0),
      ∫ r in (0 : ℝ)..u, g r.toNNReal ≤ Λ →
      ∀ N : Ω → Matrix (Fin d) (Fin d) ℝ,
        TendstoInL2 P (fun (n : ℕ) (ω : Ω) => ((List.range (2 ^ n)).reverse.map fun j : ℕ =>
          1 + Real.sqrt (g ((j : ℝ≥0) * u / (2 ^ n : ℕ))) •
            meshIncrement (fun r ω => (jacobian (fun y => (W r ω y : Fin d → ℝ)) x)ᵀ) u (2 ^ n) j ω).prod)
          atTop N →
        Integrable (fun ω => frobNorm (compE φ 0 u ω x - N ω) ^ 2) P ∧
          ∫ ω, frobNorm (compE φ 0 u ω x - N ω) ^ 2 ∂P ≤ C * γ := by
  obtain ⟨C, hC⟩ := integral_frobNorm_compE_sub_le_of_riemann hd hQ (Λ + 1)
  exact ⟨C, fun {Ω} _ P _ W hW γ hγ g hgc hg φ hφ x u hΛ N hN =>
    hC P W hW γ hγ g hgc hg φ hφ x u (eventually_sum_mul_le_of_intervalIntegral_le g hgc u Λ hΛ) N hN⟩

end MatrixChaos
