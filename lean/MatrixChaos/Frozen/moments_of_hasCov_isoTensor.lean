module

import MatrixChaos.Provider.moments_of_hasCov_isoTensor
public import MatrixChaos.Frozen.Defs.matrixIntegral
public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.isoTensor
public import MatrixChaos.Frozen.Defs.tensorC
public import MatrixChaos.Frozen.Defs.tensorH
public import MatrixChaos.Frozen.Defs.tensorB
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `moments_of_hasCov_isoTensor`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:36-59`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Lemma 2.2(ii). -/
theorem moments_of_hasCov_isoTensor (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hcov : HasCov P G (isoTensor d σS2 σΩ2)) :
    matrixIntegral P (fun ω => G ω * G ω) = tensorH σS2 σΩ2 • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
    matrixIntegral P (fun ω => (G ω)ᵀ * G ω) = tensorC σS2 σΩ2 • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
    matrixIntegral P (fun ω => G ω * (G ω)ᵀ) = tensorC σS2 σΩ2 • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
    ∀ e : Fin d → ℝ, e ⬝ᵥ e = 1 →
      ∫ ω, (e ⬝ᵥ (G ω *ᵥ e)) ^ 2 ∂P = tensorB d σS2 ∧
      ∫ ω, (G ω *ᵥ e) ⬝ᵥ (G ω *ᵥ e) ∂P = tensorC σS2 σΩ2 :=
  by exact MatrixChaos.Provider.moments_of_hasCov_isoTensor hd hS hΩ hcov

end MatrixChaos
