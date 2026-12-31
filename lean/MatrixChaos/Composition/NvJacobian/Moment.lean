module

public import MatrixChaos.Composition.NvJacobian.Gaussian
public import Mathlib.Analysis.Normed.Group.Basic
import MatrixChaos.Composition.Instance.Moments
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Fourth moments of the increments of the transposed Jacobians

The increment `(D W_t - D W_s)(x)ᵗ`, as an element of `Fin d → Fin d → ℝ` with the sup norm, is
dominated by the operator norm of the first jet of the noise increment. Hence
`E ‖J_t - J_s‖⁴ ≤ C |t - s|²` on bounded time intervals (Kolmogorov, `p = 4`, `q = 2`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
variable {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private theorem nvJac_sub_norm_le (hW : IsCompNoise P W Q) (x : EuclideanSpace ℝ (Fin d))
    (s t : ℝ≥0) (ω : Ω) :
    ‖(nvJacE W x t ω - nvJacE W x s ω)‖ ≤
      ‖iteratedFDeriv ℝ 1 (fun z => W t ω z - W s ω z) x‖ := by
  rw [norm_iteratedFDeriv_one]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => ?_
  have hd (u : ℝ≥0) : DifferentiableAt ℝ (W u ω) x := ((hW.smooth u ω).differentiable (by simp)) x
  have h : nvJac W x t ω k l - nvJac W x s ω k l =
      fderiv ℝ (fun z => W t ω z - W s ω z) x (EuclideanSpace.single k 1) l := by
    rw [fderiv_fun_sub (hd t) (hd s)]
    simp only [nvJac, nvJac_apply_fderiv, _root_.sub_apply, PiLp.sub_apply]
  show ‖nvJac W x t ω k l - nvJac W x s ω k l‖ ≤ _
  rw [Real.norm_eq_abs, h]
  calc |_| ≤ ‖fderiv ℝ (fun z => W t ω z - W s ω z) x (EuclideanSpace.single k 1)‖ := by
        simpa only [Real.norm_eq_abs] using
          PiLp.norm_apply_le (fderiv ℝ (fun z => W t ω z - W s ω z) x (EuclideanSpace.single k 1)) l
    _ ≤ ‖fderiv ℝ (fun z => W t ω z - W s ω z) x‖ * ‖(EuclideanSpace.single k (1 : ℝ))‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = _ := by simp

/-- The increments of the transposed Jacobians have fourth moments of order `|t - s|²`. -/
theorem IsCompNoise.nvJac_moment (hW : IsCompNoise P W Q) (hQ : IsIsotropicDivFreeCov Q)
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ≥0) :
    ∃ M : ℝ≥0, ∀ s ≤ T, ∀ t ≤ T,
      ∫⁻ ω, ‖(nvJacE W x s ω - nvJacE W x t ω)‖ₑ ^ (4 : ℝ) ∂P ≤
        M * edist s t ^ (2 : ℝ) := by
  obtain ⟨C, hC⟩ := hW.increment_moment hQ T 4
  have key : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      ∫⁻ ω, ‖(nvJacE W x t ω - nvJacE W x s ω)‖ₑ ^ (4 : ℝ) ∂P ≤
        (max C 0).toNNReal * edist s t ^ (2 : ℝ) := by
    intro s t hst htT
    obtain ⟨hi, hb⟩ := hC 1 (by norm_num) hst htT x
    have hδ : ((t - s : ℝ≥0) : ℝ) = (t : ℝ) - s := NNReal.coe_sub hst
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal (‖iteratedFDeriv ℝ 1 (fun z => W t ω z - W s ω z) x‖ ^ 4) ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          simpa only [Real.rpow_ofNat] using pow_le_pow_left₀ (norm_nonneg _)
            (nvJac_sub_norm_le hW x s t ω) 4
      _ = ENNReal.ofReal (∫ ω, ‖iteratedFDeriv ℝ 1 (fun z => W t ω z - W s ω z) x‖ ^ 4 ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun ω => by positivity)).symm
      _ ≤ ENNReal.ofReal (C * ((t : ℝ) - s) ^ 2) := by
          refine ENNReal.ofReal_le_ofReal (hb.trans_eq ?_)
          rw [hδ]
          norm_num
      _ ≤ _ := by
          have e1 : edist s t = ENNReal.ofReal ((t : ℝ) - s) := by
            rw [edist_dist, NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hst))]
          rw [e1, ENNReal.rpow_two, ← ENNReal.ofReal_pow (sub_nonneg.2 (by exact_mod_cast hst))]
          show ENNReal.ofReal _ ≤ ENNReal.ofReal (max C 0) * _
          rw [← ENNReal.ofReal_mul (le_max_right C 0)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  refine ⟨(max C 0).toNNReal, fun s hs t ht => ?_⟩
  rcases le_total s t with h | h
  · simpa only [enorm_sub_rev] using key s t h ht
  · simpa only [edist_comm] using key t s h hs

end MatrixChaos
