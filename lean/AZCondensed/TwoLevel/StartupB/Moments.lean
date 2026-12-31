module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Algsuperdiff.Section3.Provider.Corrector.FreshShellDecorrelation
import Algsuperdiff.Section5.Support.VectorPairing

/-! # Finite-order moment calculus for the expansion integrands -/

public section

open MeasureTheory Homogenization
open Algsuperdiff Algsuperdiff.Section3
open scoped ENNReal

namespace AZCondensed.TwoLevel

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem startup_moments_mul {f g : Ω → ℝ}
    (hf : ∀ q : ℝ, 1 ≤ q → MemLp f (ENNReal.ofReal q) μ)
    (hg : ∀ q : ℝ, 1 ≤ q → MemLp g (ENNReal.ofReal q) μ) {q : ℝ} (hq : 1 ≤ q) :
    MemLp (fun ω ↦ f ω * g ω) (ENNReal.ofReal q) μ := by
  have hp : 0 < 2 * q := by linarith
  have hh : Real.HolderTriple (2 * q) (2 * q) q :=
    ⟨by field_simp; norm_num, hp, hp⟩
  let : ENNReal.HolderTriple (ENNReal.ofReal (2 * q)) (ENNReal.ofReal (2 * q)) (ENNReal.ofReal q) :=
    hh.ennrealOfReal
  exact (hf (2 * q) (by linarith)).mul (hg (2 * q) (by linarith))

theorem startup_moments_rpow [IsFiniteMeasure μ] {f : Ω → ℝ} (h₀ : ∀ ω, 0 ≤ f ω)
    (hf : ∀ q : ℝ, 1 ≤ q → MemLp f (ENNReal.ofReal q) μ)
    {r : ℝ} (hr : 0 ≤ r) {q : ℝ} (_hq : 1 ≤ q) :
    MemLp (fun ω ↦ f ω ^ r) (ENNReal.ofReal q) μ := by
  rcases hr.eq_or_lt with rfl | hr
  · simpa only [Real.rpow_zero] using (memLp_const (1 : ℝ) (p := ENNReal.ofReal q) (μ := μ))
  have hs : MemLp f (ENNReal.ofReal (q * r)) μ :=
    (hf (max 1 (q * r)) (le_max_left _ _)).mono_exponent (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hh := hs.norm_rpow_div (ENNReal.ofReal r)
  rw [← ENNReal.ofReal_div_of_pos hr, mul_div_cancel_right₀ _ hr.ne', ENNReal.toReal_ofReal hr.le] at hh
  simpa only [Real.norm_eq_abs, abs_of_nonneg (h₀ _)] using hh

theorem startup_moments_vec_sub {d : ℕ} {a b : Ω → Vec d}
    (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) {q : ℝ}
    (h₁ : MemLp (fun ω ↦ Book.Ch02.vecNorm (a ω)) (ENNReal.ofReal q) μ)
    (h₂ : MemLp (fun ω ↦ Book.Ch02.vecNorm (b ω)) (ENNReal.ofReal q) μ) :
    MemLp (fun ω ↦ Book.Ch02.vecNorm (a ω - b ω)) (ENNReal.ofReal q) μ := by
  refine (h₁.add h₂).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
  · exact ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable.comp_aemeasurable
      (ha.sub hb)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Book.Ch02.vecNorm_nonneg _)]
    exact norm_sub_le (WithLp.toLp 2 (a ω) : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 (b ω))

theorem startup_moments_vec_dot {d : ℕ} {a b : Ω → Vec d}
    (ha : AEMeasurable a μ) (hb : AEMeasurable b μ)
    (h₁ : ∀ q : ℝ, 1 ≤ q → MemLp (fun ω ↦ Book.Ch02.vecNorm (a ω)) (ENNReal.ofReal q) μ)
    (h₂ : ∀ q : ℝ, 1 ≤ q → MemLp (fun ω ↦ Book.Ch02.vecNorm (b ω)) (ENNReal.ofReal q) μ)
    {q : ℝ} (hq : 1 ≤ q) :
    MemLp (fun ω ↦ vecDot (a ω) (b ω)) (ENNReal.ofReal q) μ := by
  refine ((startup_moments_mul h₁ h₂ hq).const_smul (d : ℝ)).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
  · have hm := Finset.aemeasurable_sum (Finset.univ : Finset (Fin d)) fun i _ ↦
      ((measurable_pi_apply i).comp_aemeasurable ha).mul
        ((measurable_pi_apply i).comp_aemeasurable hb)
    convert hm.aestronglyMeasurable using 1
    funext ω
    simp only [Finset.sum_apply, Pi.mul_apply, Function.comp_apply, vecDot]
  · rw [Real.norm_eq_abs]
    exact (Section5.Support.abs_vecDot_le_dim_mul _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (Provider.Corrector.norm_le_vecNorm _) (Provider.Corrector.norm_le_vecNorm _)
        (norm_nonneg _) (Book.Ch02.vecNorm_nonneg _)) (Nat.cast_nonneg d))

private theorem startup_opNorm_transpose_le {d : ℕ} (A : Mat d) :
    Book.Ch02.matrixOperatorNorm A.transpose ≤ (d : ℝ) ^ 2 * Book.Ch02.matrixOperatorNorm A := by
  calc
    _ ≤ Book.Ch02.matrixFrobeniusNorm A.transpose := Book.Ch02.matrixOperatorNorm_le_matrixFrobeniusNorm _
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |A j i| := Book.Ch02.matrixFrobeniusNorm_le_sum_abs_entries _
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, Book.Ch02.matrixOperatorNorm A :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Book.Ch02.abs_entry_le_matrixOperatorNorm A j i
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      ring

theorem startup_moments_transpose_mulVec {d : ℕ} {A : Ω → Mat d} {v : Ω → Vec d}
    (hA : AEMeasurable A μ) (hv : AEMeasurable v μ)
    (h₁ : ∀ q : ℝ, 1 ≤ q → MemLp (fun ω ↦ Book.Ch02.matrixOperatorNorm (A ω)) (ENNReal.ofReal q) μ)
    (h₂ : ∀ q : ℝ, 1 ≤ q → MemLp (fun ω ↦ Book.Ch02.vecNorm (v ω)) (ENNReal.ofReal q) μ)
    {q : ℝ} (hq : 1 ≤ q) :
    MemLp (fun ω ↦ Book.Ch02.vecNorm (matVecMul (matTranspose (A ω)) (v ω))) (ENNReal.ofReal q) μ := by
  refine ((startup_moments_mul h₁ h₂ hq).const_smul ((d : ℝ) ^ 2)).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
  · have hc : Continuous (fun t : Mat d × Vec d ↦ t.1.transpose.mulVec t.2) :=
      continuous_fst.matrix_transpose.matrix_mulVec continuous_snd
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable.comp_aemeasurable
      (hc.measurable.comp_aemeasurable (hA.prodMk hv))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Book.Ch02.vecNorm_nonneg _)]
    exact (Book.Ch02.vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm _ _).trans (by
      change _ ≤ (d : ℝ) ^ 2 * (_ * _)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (startup_opNorm_transpose_le _) (Book.Ch02.vecNorm_nonneg _))

end AZCondensed.TwoLevel
