module

import MatrixChaos.Provider.integral_compInvFlow_and_matrixIntegral_compE
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compInvFlow
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.matrixIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `integral_compInvFlow_and_matrixIntegral_compE`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:246-252`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Proposition 3.3(iii), last sentence: `E[Y_t(x)] = x` and `E[E_t(x)] = Id`. -/
theorem integral_compInvFlow_and_matrixIntegral_compE (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) {γ : ℝ} (hγ : 0 < γ)
    (hφ : IsCompFlow P W (fun _ => γ) φ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    (Integrable (fun ω => compInvFlow φ 0 t ω x) P ∧ ∫ ω, compInvFlow φ 0 t ω x ∂P = x) ∧
      (∀ i j, Integrable (fun ω => compE φ 0 t ω x i j) P) ∧
        matrixIntegral P (fun ω => compE φ 0 t ω x) = 1 :=
  by exact MatrixChaos.Provider.integral_compInvFlow_and_matrixIntegral_compE hd hQ hW hγ hφ t x

end MatrixChaos
