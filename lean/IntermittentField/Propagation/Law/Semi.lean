module

public import IntermittentField.Propagation.Semigroup.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-! # The semigroup on one and two copies

`𝒫_u f (V, …, V) = ∫ f (V F_u(ω)) dP₀` for `N = 1` and `𝒫_u f ![V, V'] = ∫ f (V F_u(ω), V' F_u(ω')) d(P₀ ⊗ P₀)`
for `N = 2`: the product measure `Measure.pi` on `Fin N → Ω₀` is `P₀` resp. `P₀ ⊗ P₀`. -/

public section

open MeasureTheory Homogenization
open scoped NNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d r : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {G₀ : ℝ≥0 → Ω₀ → Mat d}

theorem pglaw_semi_one (hG : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) (u : ℝ≥0)
    (f : (Fin r → Mat d) → ℝ) (U : Fin r → Mat d) :
    pgsemiP hG u (fun V : Fin 1 → Fin r → Mat d ↦ f (V 0)) (fun _ ↦ U) =
      ∫ ω, f (fun j ↦ U j * MatrixChaos.brownianSL hG u ω) ∂P₀ := by
  unfold pgsemiP
  exact (measurePreserving_funUnique P₀ (Fin 1)).integral_comp'
    (g := fun ω ↦ f (fun j ↦ U j * MatrixChaos.brownianSL hG u ω))

theorem pglaw_semi_two (hG : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) (u : ℝ≥0)
    (f : (Fin r → Mat d) × (Fin r → Mat d) → ℝ) (U : (Fin r → Mat d) × (Fin r → Mat d)) :
    pgsemiP hG u (fun V : Fin 2 → Fin r → Mat d ↦ f (V 0, V 1)) ![U.1, U.2] =
      ∫ ω, f ((fun j ↦ U.1 j * MatrixChaos.brownianSL hG u ω.1),
        (fun j ↦ U.2 j * MatrixChaos.brownianSL hG u ω.2)) ∂P₀.prod P₀ := by
  unfold pgsemiP
  exact (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ P₀)).integral_comp'
    (g := fun ω ↦ f ((fun j ↦ U.1 j * MatrixChaos.brownianSL hG u ω.1),
        (fun j ↦ U.2 j * MatrixChaos.brownianSL hG u ω.2)))

end IntermittentField
