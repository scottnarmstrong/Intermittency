module

public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Pairing a radial readout with an independent centered matrix. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Slopes

local instance bandRowCenteredPairingContinuousENorm {d : ℕ} : ContinuousENorm (Mat d) :=
  SeminormedAddGroup.toContinuousENorm

private theorem abs_band_row_coefficient_le {d : ℕ} (p : ℝ) (hp : 2 ≤ p) (Q : Mat d) (v : Vec d)
    (i j : Fin d) :
    let b := matVecMul Q.transpose v
    |b j * vecNorm b ^ (p - 2) * v i| ≤ matrixOperatorNorm Q ^ (p - 1) * vecNorm v ^ p := by
  intro b
  have ha (u : Vec d) (k : Fin d) : |u k| ≤ vecNorm u := by
    exact PiLp.norm_apply_le (p := 2) (β := fun _ : Fin d ↦ ℝ) (WithLp.toLp 2 u) k
  have ht : matrixOperatorNorm Q.transpose = matrixOperatorNorm Q := by
    rw [matrixOperatorNorm_eq_l2_opNorm, matrixOperatorNorm_eq_l2_opNorm,
      show Q.transpose = Q.conjTranspose by ext i j; rfl, Matrix.l2_opNorm_conjTranspose]
  have hb : vecNorm b ≤ matrixOperatorNorm Q * vecNorm v := by
    simpa only [ht] using vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm Q.transpose v
  have hp₁ : 0 ≤ p - 1 := by linarith
  have hb₀ : 0 ≤ vecNorm b := vecNorm_nonneg _
  have hv₀ : 0 ≤ vecNorm v := vecNorm_nonneg _
  have hQ₀ : 0 ≤ matrixOperatorNorm Q := matrixOperatorNorm_nonneg _
  have hp₂ : 0 ≤ p - 2 := sub_nonneg.2 hp
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hb₀ _)]
  calc
    _ ≤ vecNorm b * vecNorm b ^ (p - 2) * vecNorm v := by gcongr; exact ha _ _; exact ha _ _
    _ = vecNorm b ^ (p - 1) * vecNorm v := by
      nth_rw 1 [← Real.rpow_one (vecNorm b)]
      rw [← Real.rpow_add_of_nonneg hb₀ zero_le_one hp₂, show 1 + (p - 2) = p - 1 by ring]
    _ ≤ (matrixOperatorNorm Q * vecNorm v) ^ (p - 1) * vecNorm v :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hb₀ hb hp₁) hv₀
    _ = _ := by
      rw [Real.mul_rpow hQ₀ hv₀, mul_assoc]
      nth_rw 2 [← Real.rpow_one (vecNorm v)]
      rw [← Real.rpow_add_of_nonneg hv₀ hp₁ zero_le_one, sub_add_cancel]

/-- Conditioning on the matrix and vector in the radial coefficient leaves
a centered readout of the independent matrix. -/
theorem integral_radial_pairing_eq_zero_of_indepFun
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Q S : Ω → Mat d} {v : Ω → Vec d}
    (p : ℝ) (hp : 2 ≤ p) (hQ : Measurable Q) (hv : Measurable v)
    (hIQ : Integrable (fun ω ↦ matrixOperatorNorm (Q ω) ^ (p - 1)) μ)
    (hIv : Integrable (fun ω ↦ vecNorm (v ω) ^ p) μ)
    (hi : IndepFun Q v μ) (hc : IndepFun (fun ω ↦ (Q ω, v ω)) S μ)
    (hIS : Integrable S μ) (hS : (∫ ω, S ω ∂μ) = 0) :
    let F (ω : Ω) :=
      let b := matVecMul (Q ω).transpose (v ω)
      vecDot (vecNorm b ^ (p - 2) • b) (matVecMul (S ω).transpose (v ω))
    Integrable F μ ∧ (∫ ω, F ω ∂μ) = 0 := by
  intro F
  let G (t : Mat d × Vec d) := matVecMul t.1.transpose t.2
  let U (i j : Fin d) (t : Mat d × Vec d) := G t j * vecNorm (G t) ^ (p - 2) * t.2 i
  have hG : Measurable G :=
    (continuous_fst.matrix_transpose.matrix_mulVec continuous_snd).measurable
  have hU (i j : Fin d) : Measurable (U i j) :=
    (((measurable_pi_apply j).comp hG).mul
      (((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable.comp hG).pow_const _)).mul
      ((measurable_pi_apply i).comp measurable_snd)
  have he (ω : Ω) : F ω = ∑ j : Fin d, ∑ i : Fin d, U i j (Q ω, v ω) * S ω i j := by
    change (vecNorm (G (Q ω, v ω)) ^ (p - 2) • G (Q ω, v ω)) ⬝ᵥ (S ω).transpose.mulVec (v ω) = _
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [U]
      ring
  have hUV := hi.comp (ShellField.continuous_matrixOperatorNorm.measurable.pow_const (p - 1))
    ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable.pow_const p)
  have hB := hUV.integrable_mul hIQ hIv
  have hterm (i j : Fin d) :
      Integrable (fun ω ↦ U i j (Q ω, v ω) * S ω i j) μ ∧
        (∫ ω, U i j (Q ω, v ω) * S ω i j ∂μ) = 0 := by
    have hUI : Integrable (fun ω ↦ U i j (Q ω, v ω)) μ :=
      hB.mono' ((hU i j).comp (hQ.prodMk hv)).aestronglyMeasurable
        (.of_forall fun ω ↦ abs_band_row_coefficient_le p hp (Q ω) (v ω) i j)
    have hSI := (hIS.eval i).eval j
    have hmean : (∫ ω, S ω i j ∂μ) = 0 := by
      have hh := (congrFun (eval_integral (fun k ↦ hIS.eval k) i) j).trans
        (eval_integral (fun k ↦ (hIS.eval i).eval k) j)
      exact hh.symm.trans (congrFun (congrFun hS i) j)
    have hstar := hc.comp (hU i j) ((measurable_pi_apply j).comp (measurable_pi_apply i))
    refine ⟨hstar.integrable_mul hUI hSI, ?_⟩
    have H : (∫ ω, U i j (Q ω, v ω) * S ω i j ∂μ) =
        (∫ ω, U i j (Q ω, v ω) ∂μ) * (∫ ω, S ω i j ∂μ) :=
      hstar.integral_fun_mul_eq_mul_integral hUI.aestronglyMeasurable hSI.aestronglyMeasurable
    rw [H, hmean, mul_zero]
  have hrow (j : Fin d) : Integrable (fun ω ↦ ∑ i : Fin d, U i j (Q ω, v ω) * S ω i j) μ :=
    integrable_finsetSum _ fun i _ ↦ (hterm i j).1
  rw [show F = (fun ω ↦ ∑ j : Fin d, ∑ i : Fin d, U i j (Q ω, v ω) * S ω i j) from funext he]
  refine ⟨integrable_finsetSum _ fun j _ ↦ hrow j, ?_⟩
  rw [integral_finsetSum _ fun j _ ↦ hrow j]
  exact Finset.sum_eq_zero fun j _ ↦ (integral_finsetSum _ fun i _ ↦ (hterm i j).1).trans
    (Finset.sum_eq_zero fun i _ ↦ (hterm i j).2)

end AZCondensed.Slopes
