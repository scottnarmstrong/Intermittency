module

public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Prelim.Perturb.CubeResponse

/-!
# Squared estimate for the constant offset in a smooth perturbation

This is the constant-shift step of AZ §5.4, source line 200.
-/

public section

open Homogenization Homogenization.Book.Ch02

namespace AnomalousScaling

variable {d : ℕ}

/-- The sharper squared estimate for the constant offset, keeping the original comparator. -/
theorem coarseJ_add_constant_skew_sq_le {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube R x l) a) {H : Mat d} (hH : matTranspose H = -H)
    {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) :
    let D := σ⁻¹ * matrixOperatorNorm H
    coarseJ (rotCube R x l) (fun y ↦ a y + H) σ ≤
      (1 + D) ^ 2 * (1 + δ) * coarseJ (rotCube R x l) a σ + (1 + δ⁻¹) * D ^ 2 := by
  let J := coarseJ (rotCube R x l) a σ
  let J' := coarseJ (rotCube R x l) (fun y ↦ a y + H) σ
  let D := σ⁻¹ * matrixOperatorNorm H
  let X := (1 + D) * Real.sqrt J
  have hD : 0 ≤ D := mul_nonneg (inv_nonneg.2 hσ.le) (matrixOperatorNorm_nonneg H)
  have hJ : 0 ≤ J := coarseJ_nonneg ..
  have hJ' : 0 ≤ J' := coarseJ_nonneg ..
  have hroot : Real.sqrt (1 + J) ≤ 1 + Real.sqrt J := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt hJ]
    linarith [Real.sqrt_nonneg J]
  have hshift : Real.sqrt J' ≤ Real.sqrt J + D * Real.sqrt (1 + J) := by
    simpa only [div_self hσ.ne', div_self (Real.sqrt_pos.2 hσ).ne', sub_self, abs_zero,
      zero_add, one_mul, J, J', D] using coarseJ_sqrt_add_constant_skew hR ha hH hσ hσ
  have hsum : Real.sqrt J' ≤ X + D := calc
    _ ≤ Real.sqrt J + D * Real.sqrt (1 + J) := hshift
    _ ≤ Real.sqrt J + D * (1 + Real.sqrt J) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hroot hD) _
    _ = _ := by dsimp [X]; ring
  have hYoung : (X + D) ^ 2 ≤ (1 + δ) * X ^ 2 + (1 + δ⁻¹) * D ^ 2 := by
    have h := sq_nonneg (Real.sqrt δ * X - (Real.sqrt δ)⁻¹ * D)
    have hδr : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.2 hδ).ne'
    rw [sub_sq, mul_pow (Real.sqrt δ) X, mul_pow (Real.sqrt δ)⁻¹ D, inv_pow, Real.sq_sqrt hδ.le,
      show 2 * (Real.sqrt δ * X) * ((Real.sqrt δ)⁻¹ * D) =
          2 * X * D by
        calc
          _ = (Real.sqrt δ * (Real.sqrt δ)⁻¹) * (2 * X * D) := by ring
          _ = _ := by rw [mul_inv_cancel₀ hδr, one_mul]] at h
    linarith only [h, show (X + D) ^ 2 - ((1 + δ) * X ^ 2 + (1 + δ⁻¹) * D ^ 2) =
      -(δ * X ^ 2 - 2 * X * D + δ⁻¹ * D ^ 2) by ring]
  change J' ≤ _
  rw [← Real.sq_sqrt hJ']
  refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsum 2).trans (hYoung.trans_eq ?_)
  rw [show X = (1 + D) * Real.sqrt J from rfl, mul_pow, Real.sq_sqrt hJ]
  change (1 + δ) * ((1 + D) ^ 2 * J) + (1 + δ⁻¹) * D ^ 2 =
    (1 + D) ^ 2 * (1 + δ) * J + (1 + δ⁻¹) * D ^ 2
  ring

end AnomalousScaling
