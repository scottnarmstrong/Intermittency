module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
import MatrixChaos.Brownian.Api.Basic
import MatrixChaos.Common.Gaussian.Law
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Gaussian laws on an interval -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos.Brownian.Mesh

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {G G' : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- Brownian motions with the same covariance parameters have the same marginal laws. -/
theorem identDistrib_brownian_eval (hG : IsSlBrownian P G σS2 σΩ2)
    (hG' : IsSlBrownian P G' σS2 σΩ2) (t : ℝ≥0) : IdentDistrib (G t) (G' t) P P := by
  let := hG.gaussian.isProbabilityMeasure
  have h : IsGaussianProcess (E := Fin d → Fin d → ℝ) G P := hG.gaussian
  have h' : IsGaussianProcess (E := Fin d → Fin d → ℝ) G' P := hG'.gaussian
  exact Gaussian.identDistrib_of_hasCov (h.hasGaussianLaw_eval t) (h'.hasGaussianLaw_eval t)
    (hG.cov t) (hG'.cov t)

/-- An increment has the law of the marginal at its elapsed time. -/
theorem identDistrib_brownian_increment (hG : IsSlBrownian P G σS2 σΩ2) {a b : ℝ≥0}
    (hab : a ≤ b) : IdentDistrib (fun ω => G b ω - G a ω) (G (b - a)) P P := by
  simpa only [add_tsub_cancel_of_le hab] using
    identDistrib_brownian_eval (hG.shift a) hG (b - a)

/-- The marginal at time `t` is distributed as the unit-time marginal scaled by `√t`. -/
theorem identDistrib_brownian_sqrt_smul (hG : IsSlBrownian P G σS2 σΩ2) (t : ℝ≥0) :
    IdentDistrib (G t) (fun ω => Real.sqrt (t : ℝ) • G 1 ω) P P := by
  let := hG.gaussian.isProbabilityMeasure
  have h : IsGaussianProcess (E := Fin d → Fin d → ℝ) G P := hG.gaussian
  let s := Real.sqrt (t : ℝ)
  have hc : HasCov P (fun ω => s • G 1 ω) (fun i j k l => (t : ℝ) * isoTensor d σS2 σΩ2 i j k l) := by
    refine ⟨fun i j => ⟨((hG.cov 1).1 i j).1.const_mul s, ?_⟩, ?_⟩
    · simp only [Matrix.smul_apply, smul_eq_mul, integral_const_mul, ((hG.cov 1).1 i j).2, mul_zero]
    · funext i j k l
      have he := congrFun (congrFun (congrFun (congrFun (hG.cov 1).2 i) j) k) l
      simp only [covTensor, NNReal.coe_one, one_mul] at he
      simp only [covTensor, Matrix.smul_apply, smul_eq_mul]
      calc
        _ = ∫ ω, s ^ 2 * (G 1 ω i j * G 1 ω k l) ∂P :=
          integral_congr_ae (.of_forall fun _ => by dsimp only; ring)
        _ = _ := by rw [integral_const_mul, Real.sq_sqrt t.coe_nonneg, he]
  exact Gaussian.identDistrib_of_hasCov (h.hasGaussianLaw_eval t)
    ((h.smul fun _ => s).hasGaussianLaw_eval 1) (hG.cov t) hc

end MatrixChaos.Brownian.Mesh
