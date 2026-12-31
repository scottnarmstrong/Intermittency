module

public import MatrixChaos.Composition.Double.Cells.Jacobian
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.TendstoInL2
import MatrixChaos.Composition.Double.Coupling3.Limit
import MatrixChaos.Composition.Double.Coupling3.Riemann
import MatrixChaos.Frozen.tendsto_compEulerBack

/-! # `E_u(x)` against `E_u(x')` (`sections/07-pf-composition.tex:73`)

For the composition chaos with intensity `0 ≤ g ≤ γ`, `∫₀ᵘ g ≤ Λ` (e.g. `g = γ`, `u ≤ Λ / γ`) and `e^u |x - x'| ≤ R`,
`E|E_u(x) - E_u(x')|_F² ≤ C γ (1 + R²)`, with `C` depending only on `d`, `Q`, `Λ`: the
`L²` limit of `IsCompNoise.integral_frobNorm_jacobian_compEulerBack_sub_two_le`
(the transposed Jacobians of the backward schemes converge to `compE`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology Finset
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- **The oscillation of `E_u` on a cube**, for a continuous intensity `0 ≤ g ≤ γ` with
`∫₀ᵘ g ≤ Λ`. -/
theorem integral_frobNorm_compE_sub_compE_le_gen (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (Λ : ℝ) :
    ∃ C : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), IsCompNoise P W Q →
      ∀ γ : ℝ, 0 < γ → ∀ g : ℝ≥0 → ℝ, Continuous g → (∀ r, 0 ≤ g r ∧ g r ≤ γ) →
      ∀ φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        IsCompFlow P W g φ → ∀ u : ℝ≥0, ∫ r in (0 : ℝ)..u, g r.toNNReal ≤ Λ →
      ∀ (x x' : EuclideanSpace ℝ (Fin d)) (R : ℝ), Real.exp u * ‖x - x'‖ ≤ R →
      Integrable (fun ω => frobNorm (compE φ 0 u ω x - compE φ 0 u ω x') ^ 2) P ∧
        ∫ ω, frobNorm (compE φ 0 u ω x - compE φ 0 u ω x') ^ 2 ∂P ≤ C * γ * (1 + R ^ 2) := by
  obtain ⟨C, hC⟩ := IsCompNoise.integral_frobNorm_jacobian_compEulerBack_sub_two_le hd hQ (Λ + 1)
  refine ⟨C, fun {Ω} _ P _ W hW γ hγ g hgc hg φ hφ u hu x x' R hR => ?_⟩
  have hJ := fun y => (MatrixChaos.tendsto_compEulerBack hd hQ hW hgc hφ (s := 0) (t := u)
    (zero_le (a := u)) y).2
  have hev : ∀ᶠ n : ℕ in atTop, (u : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_ge_atTop
      (u : ℝ)] with n hn
    simpa using hn
  refine integral_frobNorm_sub_le_of_tendstoInL2 (hJ x) (hJ x') ?_
  filter_upwards [hev, eventually_sum_mul_le_of_intervalIntegral_le g hgc u Λ hu] with n hn hn'
  exact (hC P W hW u γ hγ g hg (2 ^ n) (by positivity) hn hn' x x' R hR).2


end MatrixChaos
