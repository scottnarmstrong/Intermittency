module

public import Homogenization.Sobolev.Foundations.CoerciveH1
public import Homogenization.CoarseGraining.Definitions

/-! # Energy of a zero-trace Poisson solution. -/

public section

open MeasureTheory Homogenization
open scoped RealInnerProductSpace

namespace AZCondensed.Prelim

/-- Equation (3.11). Testing the zero-trace Poisson equation gives the normalized energy identity,
Cauchy–Schwarz bound, and contraction. The proof applies on any domain. -/
theorem poisson_energy {d : ℕ} {U : Set (Vec d)}
    (v : H10Function U) (F : Vec d → Vec d) (hF : MemVectorL2 U F)
    (hv : ∀ w : H10Function U,
      (∫ x in U, vecDot (v.toH1Function.grad x) (w.toH1Function.grad x)) =
        ∫ x in U, vecDot (F x) (w.toH1Function.grad x)) :
    let V := Real.sqrt (volumeAverage U (fun x ↦ vecNormSq (v.toH1Function.grad x)))
    let G := Real.sqrt (volumeAverage U (fun x ↦ vecNormSq (F x)))
    V ^ 2 = volumeAverage U (fun x ↦ vecDot (F x) (v.toH1Function.grad x)) ∧
      volumeAverage U (fun x ↦ vecDot (F x) (v.toH1Function.grad x)) ≤ G * V ∧ V ≤ G := by
  let D := v.toH1Function.gradToHilbertVectorL2
  let H := toHilbertVectorL2OfVecField hF
  let c := (volume U).toReal⁻¹
  have hc : 0 ≤ c := by positivity
  have hD : ∫ x in U, vecNormSq (v.toH1Function.grad x) = ‖D‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (inner_toHilbertVectorL2OfVecField_eq_integral
      v.toH1Function.grad_memVectorL2 v.toH1Function.grad_memVectorL2).symm
  have hH : ∫ x in U, vecNormSq (F x) = ‖H‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (inner_toHilbertVectorL2OfVecField_eq_integral hF hF).symm
  have hpair : ∫ x in U, vecDot (F x) (v.toH1Function.grad x) = ⟪H, D⟫ :=
    (inner_toHilbertVectorL2OfVecField_eq_integral hF v.toH1Function.grad_memVectorL2).symm
  have he : ‖D‖ ^ 2 = ⟪H, D⟫ := by
    rw [← hD, ← hpair]
    exact hv v
  have hnorm : ‖D‖ ≤ ‖H‖ := by
    have h := (abs_real_inner_le_norm H D)
    rw [← he, abs_of_nonneg (sq_nonneg _)] at h
    rcases (norm_nonneg D).eq_or_lt with h0 | h0
    · rw [← h0]
      exact norm_nonneg H
    · exact le_of_mul_le_mul_right (by rwa [← pow_two]) h0
  dsimp only
  unfold volumeAverage
  change Real.sqrt (c * _) ^ 2 = c * _ ∧ c * _ ≤ Real.sqrt (c * _) * Real.sqrt (c * _) ∧ _
  rw [hD, hH, hpair, Real.sqrt_mul hc, Real.sqrt_sq (norm_nonneg D),
    Real.sqrt_mul hc, Real.sqrt_sq (norm_nonneg H)]
  simp only [mul_pow, Real.sq_sqrt hc]
  refine ⟨congrArg (c * ·) he, ?_, ?_⟩
  · rw [show (Real.sqrt c * ‖H‖) * (Real.sqrt c * ‖D‖) =
        c * (‖H‖ * ‖D‖) by
          calc
            _ = (Real.sqrt c) ^ 2 * (‖H‖ * ‖D‖) := by ring
            _ = _ := by rw [Real.sq_sqrt hc]]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm H D)) hc
  · exact mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg c)

end AZCondensed.Prelim
