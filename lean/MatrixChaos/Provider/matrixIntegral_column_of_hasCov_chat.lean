module

public import MatrixChaos.Frozen.Defs.matrixIntegral
public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.chat
import MatrixChaos.Tensor.Gaussian.SecondMoments

/-! Proof of `MatrixChaos.matrixIntegral_column_of_hasCov_chat` ((e.chat.column)). -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : Ω → Matrix (Fin d) (Fin d) ℝ}

theorem matrixIntegral_column_of_hasCov_chat (hd : 2 ≤ d) (hcov : HasCov P G (chat d))
    (e : Fin d → ℝ) :
    matrixIntegral P (fun ω => vecMulVec (G ω *ᵥ e) (G ω *ᵥ e)) =
      (1 / (((d : ℝ) - 1) * (d + 2))) •
        ((((d : ℝ) + 1) * (e ⬝ᵥ e)) • (1 : Matrix (Fin d) (Fin d) ℝ)
          - (2 : ℝ) • vecMulVec e e) := by
  have _ : IsProbabilityMeasure P := inferInstance
  have h0 : (d : ℝ) ≠ 0 := by positivity
  have h1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact sub_ne_zero.2 (by linarith)
  have h2 : (d : ℝ) + 2 ≠ 0 := by positivity
  rw [Tensor.matrixIntegral_vecMulVec_of_hasCov_isoTensor hcov e]
  ext i k
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, lambdaS,
    lambdaOmega]
  field_simp
  ring

end MatrixChaos.Provider
