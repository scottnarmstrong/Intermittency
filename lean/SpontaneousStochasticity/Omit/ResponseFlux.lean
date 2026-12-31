module

public import Homogenization.Book.Ch02.Response
import Homogenization.Book.Ch02.Theorems.CoarseGrainingEstimates
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Homogenization.Probability.LocalEllipticitySlices
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # The normalized flux residual from the linear response bound -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization Homogenization.Book.Ch02 MeasureTheory

private theorem omission_average_vecDot {d : ℕ} (U : Domain d)
    (p : Vec d) (F : Vec d → Vec d) (hF : MemVectorL2 (U : Set (Vec d)) F) :
    average U (fun x => vecDot p (F x)) = vecDot p (averageVec U F) := by
  let μ := volumeMeasureOn (U : Set (Vec d))
  have hi (i : Fin d) : IntegrableOn (fun x => p i * F x i) (U : Set (Vec d)) := by
    have hc : MemLp (fun x => F x i) 2 μ := memLp_pi_iff.mp hF i
    exact (memLp_one_iff_integrable.mp (hc.mono_exponent (by norm_num))).const_mul _
  unfold Book.Ch02.average averageVec vecDot
  rw [integral_finsetSum Finset.univ (fun i _ => hi i), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul, mul_left_comm]
  rfl

private theorem omission_average_vecDot_sub {d : ℕ} (U : Domain d)
    (p q : Vec d) (F G : Vec d → Vec d)
    (hF : MemVectorL2 (U : Set (Vec d)) F) (hG : MemVectorL2 (U : Set (Vec d)) G) :
    average U (fun x => vecDot p (F x) - vecDot q (G x)) =
      vecDot p (averageVec U F) - vecDot q (averageVec U G) := by
  have hint (r : Vec d) {f : Vec d → Vec d} (hf : MemVectorL2 (U : Set (Vec d)) f) :
      IntegrableOn (fun x => vecDot r (f x)) (U : Set (Vec d)) :=
    integrableOn_vecDot_of_memVectorL2 (memVectorL2_const r) hf
  have he : average U (fun x => vecDot p (F x) - vecDot q (G x)) =
      average U (fun x => vecDot p (F x)) - average U (fun x => vecDot q (G x)) := by
    unfold Book.Ch02.average
    rw [integral_sub (hint p hF) (hint q hG), mul_sub]
  rw [he, omission_average_vecDot U p F hF, omission_average_vecDot U q G hG]

private theorem omission_normalize_flux_direction {d : ℕ} (r : Vec d) (hr : vecNorm r ≠ 0) :
    vecNorm ((vecNorm r)⁻¹ • r) = 1 ∧
      vecDot ((vecNorm r)⁻¹ • r) r = vecNorm r := by
  have hs : vecNorm r ^ 2 = vecNormSq r := vecNorm_sq_eq_vecNormSq r
  have hnormsq : vecNorm ((vecNorm r)⁻¹ • r) ^ 2 = 1 := by
    rw [vecNorm_sq_eq_vecNormSq, vecNormSq_smul, ← hs]
    field_simp
  have hnorm : vecNorm ((vecNorm r)⁻¹ • r) = 1 := by
    nlinarith only [hnormsq, vecNorm_nonneg ((vecNorm r)⁻¹ • r)]
  refine ⟨hnorm, ?_⟩
  rw [vecDot_smul_left]
  change (vecNorm r)⁻¹ * vecNormSq r = _
  rw [← hs]
  field_simp

/-- The linear response controls the normalized flux residual in
`sections/05-contraction.tex:207`. The residual subtracts the cutoff
scalar times the mean gradient, and the energy is divided by that same
scalar. The estimate applies to a single orientation of the coefficient. -/
theorem omission_flux_defect_le_response {d : ℕ} (U : Domain d) (a : CoeffOn U)
    (u : Solution U a) (σ J : ℝ) (hσ : 0 < σ)
    (hresp : ∀ e : Vec d, vecNorm e = 1 →
      responseJ U a ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) ≤ J) :
    let r := averageFlux U a u - σ • averageGradient U a u
    σ⁻¹ * vecNorm r ≤
      Real.sqrt (σ⁻¹ * variationEnergyValue U a u) * Real.sqrt (2 * J) := by
  intro r
  rcases eq_or_ne (vecNorm r) 0 with hz | hz
  · rw [hz, mul_zero]
    positivity
  let e := (vecNorm r)⁻¹ • r
  obtain ⟨he, heq⟩ := omission_normalize_flux_direction r hz
  let A := averageFlux U a u
  let B := averageGradient U a u
  have hEll : IsAEEllipticFieldOn a.lam a.Lam (U : Set (Vec d)) a.toCoeffField :=
    ⟨U.measurableSet, a.aeStronglyMeasurable, a.aeElliptic⟩
  have hG := u.toH1.grad_memVectorL2
  have hF := hEll.memVectorL2_matVecMul hG
  have hs := Real.sqrt_pos.mpr hσ
  have havg : vecDot ((Real.sqrt σ)⁻¹ • e) A - vecDot (Real.sqrt σ • e) B =
      (Real.sqrt σ)⁻¹ * vecNorm r := by
    rw [← heq, vecDot_smul_left (Real.sqrt σ)⁻¹ e A, vecDot_smul_left (Real.sqrt σ) e B]
    have hR : vecDot e r = vecDot e A - σ * vecDot e B := by
      change vecDot e (A - σ • B) = _
      rw [sub_eq_add_neg, vecDot_add_right, vecDot_neg_right, vecDot_smul_right]
      ring
    rw [hR]
    have hcancel : (Real.sqrt σ)⁻¹ * σ = Real.sqrt σ := by
      apply (inv_mul_eq_iff_eq_mul₀ hs.ne').mpr
      exact (Real.mul_self_sqrt hσ.le).symm
    rw [mul_sub, ← mul_assoc, hcancel]
  have h := (responseCoarseGrainingEstimatesTheory U a).linear_response
    ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) u
  rw [omission_average_vecDot_sub U _ _ _ _ hF hG] at h
  change |vecDot ((Real.sqrt σ)⁻¹ • e) A - vecDot (Real.sqrt σ • e) B| ≤ _ at h
  rw [havg, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hs.le) (vecNorm_nonneg r))] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by
    exact mul_le_mul_of_nonneg_left (hresp e he) (by norm_num))) (Real.sqrt_nonneg _))
  have hnorm := mul_le_mul_of_nonneg_left h' (inv_nonneg.mpr hs.le)
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hσ.le, ← mul_assoc,
    ← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr hσ.le)] at hnorm
  exact hnorm

end SpontaneousStochasticity.Omit
