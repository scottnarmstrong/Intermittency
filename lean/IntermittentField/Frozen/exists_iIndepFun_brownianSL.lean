module

import IntermittentField.Provider.exists_iIndepFun_brownianSL
public import AnomalousScaling.Frozen.Defs.cellAvg
public import MatrixChaos.Frozen.Defs.brownianSL

/-! # `exists_iIndepFun_brownianSL`

Source: *The intermittent field*, `sections/01-statements.tex:304-318`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Non-vacuity of the limits of Corollary 3.7(b), (c): independent random matrices `X_j` with the
laws of `F_{t_j}` exist on a probability space. -/
theorem exists_iIndepFun_brownianSL {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {G₀ : ℝ≥0 → Ω₀ → Mat d}
    (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {r : ℕ} (t : Fin r → ℝ≥0) :
    ∃ (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (Xl : Fin r → Ω₁ → Mat d),
      IsProbabilityMeasure P₁ ∧ iIndepFun Xl P₁ ∧
        ∀ j, IdentDistrib (Xl j) (MatrixChaos.brownianSL hG₀ (t j)) P₁ P₀ :=
  by exact IntermittentField.Provider.exists_iIndepFun_brownianSL hG₀ t

end

end IntermittentField
