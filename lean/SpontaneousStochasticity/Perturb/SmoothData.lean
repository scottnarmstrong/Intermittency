module

public import SpontaneousStochasticity.Perturb.Size

/-! # Closed-cube (C^{1,1}) data and their induced Euclidean bounds -/

public section

namespace SpontaneousStochasticity.Perturb

open Homogenization Homogenization.Book.Ch02 Set Algsuperdiff.Frozen.Assumptions
open scoped Matrix.Norms.Elementwise NNReal

variable {d : ℕ}

theorem perturb_smooth_derivatives {z : Vec d} {r : ℝ}
    {h : Vec d → Mat d}
    (hLip : ∃ J : ℝ≥0, LipschitzOnWith J (fderivWithin ℝ h (closure (openCube z r)))
      (closure (openCube z r))) :
    let U := openCube z r
    let D := fderivWithin ℝ h (closure U)
    ContinuousOn D (closure U) ∧ ∃ J : ℝ, 0 ≤ J ∧ ∀ x ∈ U, ∀ y ∈ U,
      ShellField.matrixDerivativeNorm (D x - D y) ≤ J * vecNorm (x - y) := by
  intro U D
  obtain ⟨J, hJ⟩ := hLip
  refine ⟨hJ.continuousOn, (d : ℝ) ^ 2 * (J : ℝ), mul_nonneg (sq_nonneg _) J.coe_nonneg, ?_⟩
  intro x hx y hy
  have he : ‖D x - D y‖ ≤ (J : ℝ) * ‖x - y‖ := by
    have h := hJ.dist_le_mul x (subset_closure hx) y (subset_closure hy)
    rw [dist_eq_norm, dist_eq_norm] at h
    exact h
  calc
    _ ≤ (d : ℝ) ^ 2 * ‖D x - D y‖ := ShellField.matrixDerivativeNorm_le_sq_mul_norm _
    _ ≤ (d : ℝ) ^ 2 * ((J : ℝ) * vecNorm (x - y)) :=
      mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
        (ShellField.norm_vec_le_vecNorm _) J.coe_nonneg)) (sq_nonneg _)
    _ = _ := by ring

/-- The derivative size is nonnegative for closed-cube (C^{1,1}) fields. -/
theorem perturb_size_nonneg {z : Vec d} {m : ℤ} {s : ℝ} (hs : 0 ≤ s)
    {h : Vec d → Mat d}
    (hLip : ∃ J : ℝ≥0, LipschitzOnWith J
      (fderivWithin ℝ h (closure (openCube z ((3 : ℝ) ^ (m + 2)))))
      (closure (openCube z ((3 : ℝ) ^ (m + 2))))) :
    0 ≤ perturbSize m z s h := by
  obtain ⟨hD, J, hJ, hLip'⟩ := perturb_smooth_derivatives hLip
  obtain ⟨hA, hB, _⟩ := perturb_deriv_bounds (by positivity) hJ hD hLip'
  unfold perturbSize
  positivity

end SpontaneousStochasticity.Perturb
