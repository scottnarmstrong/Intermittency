module

public import MatrixChaos.Frozen.Defs.whiteNoiseKernel
public import MatrixChaos.Frozen.Defs.whiteNoiseMeasure
public import MatrixChaos.Frozen.Defs.kernelK
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import Mathlib.MeasureTheory.Function.L2Space
import MatrixChaos.Kernel.K2
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The integrand of the white-noise realization

Under (K2) with `κ₀ = 1` the functions `whiteNoiseKernel φ t x` (`01-statements.tex:342`) are square
integrable for `dz ds`, and their Gram matrix is `K_{t ∧ t'}(x, y)`: substitute `w = e^s z` and use
`k₀ = φ * φ̃`.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace MatrixChaos.Fields

variable {d : ℕ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}

theorem memLp_whiteNoiseKernel (h : SatisfiesK2 k₀ 1 φ) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    MemLp (whiteNoiseKernel φ t x) 2 (whiteNoiseMeasure d) := by
  let F (p : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
    Real.exp (p.2 * d / 2) * φ (Real.exp p.2 • (x - p.1))
  have hF : Continuous F := by
    have := h.2.1.continuous
    fun_prop
  let K := Metric.closedBall x 1 ×ˢ Icc (0 : ℝ) t
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hμ : whiteNoiseMeasure d K < ⊤ := by
    rw [whiteNoiseMeasure, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_closedBall_lt_top
      ((Measure.restrict_apply_le _ _).trans_lt measure_Icc_lt_top)
  have : IsFiniteMeasure ((whiteNoiseMeasure d).restrict K) :=
    ⟨(Measure.restrict_apply_univ K).trans_lt hμ⟩
  have heq : whiteNoiseKernel φ t x = K.indicator F := by
    funext p
    by_cases hs : p.2 ∈ Icc (0 : ℝ) t
    · rw [whiteNoiseKernel, indicator_of_mem hs]
      by_cases hp : p ∈ K
      · rw [indicator_of_mem hp]
      · rw [indicator_of_notMem hp]
        refine mul_eq_zero_of_right _ (by_contra fun hne => hp ⟨?_, hs⟩)
        have hz : ‖Real.exp p.2 • (x - p.1)‖ < 1 / 2 :=
          mem_ball_zero_iff.1 (h.2.2.2.2.1 (subset_tsupport φ hne))
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at hz
        have := le_mul_of_one_le_left (norm_nonneg (x - p.1)) (Real.one_le_exp hs.1)
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
        linarith
    · rw [whiteNoiseKernel, indicator_of_notMem hs, indicator_of_notMem fun hp => hs hp.2]
  rw [heq, memLp_indicator_iff_restrict hK.measurableSet]
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  exact MemLp.of_bound hF.aestronglyMeasurable C
    ((ae_restrict_mem hK.measurableSet).mono hC)

/-- The space integral at a fixed time `s` of the product of two integrands. -/
private theorem integral_dilate_mul (h : SatisfiesK2 k₀ 1 φ) (s : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ∫ z, Real.exp (s * d / 2) * φ (Real.exp s • (x - z)) *
        (Real.exp (s * d / 2) * φ (Real.exp s • (y - z))) = k₀ (Real.exp s • (x - y)) := by
  have hexp : Real.exp (s * d / 2) * Real.exp (s * d / 2) = Real.exp s ^ d := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [mul_mul_mul_comm _ (φ _), hexp, smul_sub]
  rw [integral_const_mul, Measure.integral_comp_smul volume
      (fun w => φ (Real.exp s • x - w) * φ (Real.exp s • y - w)),
    finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul,
    mul_inv_cancel_left₀ (by positivity),
    ← integral_neg_eq_self (fun w => φ (Real.exp s • x - w) * φ (Real.exp s • y - w)),
    ← neg_sub_neg (Real.exp s • y), Kernel.k2_apply_sub h, one_mul]
  refine integral_congr_ae (.of_forall fun w => ?_)
  dsimp only
  rw [mul_comm, sub_neg_eq_add, sub_neg_eq_add, sub_neg_eq_add, sub_neg_eq_add, add_comm w,
    add_comm w]

/-- The covariance of the white-noise integrals of the integrands (`01-statements.tex:342`). -/
theorem integral_whiteNoiseKernel_mul (h : SatisfiesK2 k₀ 1 φ) (t t' : ℝ≥0)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ∫ p, whiteNoiseKernel φ t x p * whiteNoiseKernel φ t' y p ∂(whiteNoiseMeasure d) =
      kernelK k₀ (min t t') x y := by
  have hint : Integrable (fun p => whiteNoiseKernel φ t x p * whiteNoiseKernel φ t' y p)
      (whiteNoiseMeasure d) :=
    (memLp_whiteNoiseKernel h t x).integrable_mul (memLp_whiteNoiseKernel h t' y)
  have hinner (s : ℝ) :
      ∫ z, whiteNoiseKernel φ t x (z, s) * whiteNoiseKernel φ t' y (z, s) =
        (Icc (0 : ℝ) (min t t' : ℝ≥0)).indicator (fun s => k₀ (Real.exp s • (x - y))) s := by
    have hI : Icc (0 : ℝ) (min t t' : ℝ≥0) = Icc (0 : ℝ) t ∩ Icc (0 : ℝ) t' := by
      rw [Icc_inter_Icc, max_self, NNReal.coe_min]
    simp only [whiteNoiseKernel, hI, ← inter_indicator_mul]
    by_cases hs : s ∈ Icc (0 : ℝ) t ∩ Icc (0 : ℝ) t'
    · simp only [indicator_of_mem hs]
      exact integral_dilate_mul h s x y
    · simp only [indicator_of_notMem hs, integral_zero]
  rw [whiteNoiseMeasure] at hint ⊢
  rw [integral_prod_symm _ hint]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.2 Icc_subset_Ici_self, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (NNReal.coe_nonneg _), kernelK]

end MatrixChaos.Fields
