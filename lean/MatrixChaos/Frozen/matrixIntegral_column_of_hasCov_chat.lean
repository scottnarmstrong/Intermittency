module

import MatrixChaos.Provider.matrixIntegral_column_of_hasCov_chat
public import MatrixChaos.Frozen.Defs.matrixIntegral
public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.chat

/-! # `matrixIntegral_column_of_hasCov_chat`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:36-59`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Lemma 2.2(iii), (e.chat.column). -/
theorem matrixIntegral_column_of_hasCov_chat (hd : 2 ≤ d) (hcov : HasCov P G (chat d))
    (e : Fin d → ℝ) :
    matrixIntegral P (fun ω => vecMulVec (G ω *ᵥ e) (G ω *ᵥ e)) =
      (1 / (((d : ℝ) - 1) * (d + 2))) •
        ((((d : ℝ) + 1) * (e ⬝ᵥ e)) • (1 : Matrix (Fin d) (Fin d) ℝ)
          - (2 : ℝ) • vecMulVec e e) :=
  by exact MatrixChaos.Provider.matrixIntegral_column_of_hasCov_chat hd hcov e

end MatrixChaos
