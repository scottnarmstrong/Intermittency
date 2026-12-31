module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compInvFlow
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.matrixIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Composition.Law.Position.Means
import MatrixChaos.Frozen.IsIsotropicDivFreeCov_apply_zero
import MatrixChaos.Frozen.tendsto_compEulerBack

/-! Proof of `MatrixChaos.integral_compInvFlow_and_matrixIntegral_compE`: the discrete means of the
backward Euler schemes pass to the `L²` limits given by `tendsto_compEulerBack`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

theorem integral_compInvFlow_and_matrixIntegral_compE (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) {γ : ℝ} (hγ : 0 < γ)
    (hφ : IsCompFlow P W (fun _ => γ) φ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    (Integrable (fun ω => compInvFlow φ 0 t ω x) P ∧ ∫ ω, compInvFlow φ 0 t ω x ∂P = x) ∧
      (∀ i j, Integrable (fun ω => compE φ 0 t ω x i j) P) ∧
        matrixIntegral P (fun ω => compE φ 0 t ω x) = 1 :=
  have hb := MatrixChaos.tendsto_compEulerBack hd hQ hW continuous_const hφ
    (show (0 : ℝ≥0) ≤ t from bot_le) x
  ⟨integral_compInvFlow_of_tendsto hd hQ hW (IsIsotropicDivFreeCov.apply_zero hd hQ) hγ t x hb.1,
    matrixIntegral_compE_of_tendsto hd hQ hW t x hb.2⟩

end MatrixChaos.Provider
