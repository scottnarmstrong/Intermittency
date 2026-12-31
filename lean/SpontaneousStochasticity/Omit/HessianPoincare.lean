module

public import SpontaneousStochasticity.Omit.BoxPoincare
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # Comparison gradient oscillation from its weak Jacobian -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization MeasureTheory Algsuperdiff.Section4.Support

/-- The normalized (L^2) seminorm is monotone under a pointwise bound on
the absolute value. The statement includes the square integrability
needed by the Bochner integral. -/
theorem omission_normalized_l2_mono {d : ℕ} {U : Set (Vec d)} {f g : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U))
    (h : ∀ᵐ x ∂volume.restrict U, ‖f x‖ ≤ ‖g x‖) :
    normalizedL2On U f ≤ normalizedL2On U g := by
  rw [normalizedL2On_eq_toReal_eLpNorm_div hf, normalizedL2On_eq_toReal_eLpNorm_div hg]
  exact div_le_div_of_nonneg_right
    (ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae hf.aestronglyMeasurable h))
    (Real.sqrt_nonneg _)

/-- The Poincaré estimate on each component of the clipped comparison
gradient, with one spatial (L^2) norm of the Jacobian on the right. -/
theorem exists_omission_hessian_poincare (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (r : ℝ), 0 < r →
      let U := openCube z r
      ∀ (u : H1Function U) (J : Vec d → ℝ), MemLp J 2 (volume.restrict U) →
      (∀ i, ∀ᵐ x ∂volume.restrict U, ‖u.grad x i‖ ≤ ‖J x‖) →
      normalizedL2On U (fun x => u.toFun x - volumeAverage U u.toFun) ≤
        C * r * normalizedL2On U J := by
  obtain ⟨C, hC, h⟩ := exists_omission_box_poincare d
  refine ⟨C * ((d : ℝ) + 1), by positivity, ?_⟩
  intro z r hr U u J hJ hDom
  have hb (i : Fin d) : normalizedL2On U (fun x => u.grad x i) ≤ normalizedL2On U J :=
    omission_normalized_l2_mono (u.gradMemL2 i) hJ (hDom i)
  have hk : 0 ≤ normalizedL2On U J := normalizedL2On_nonneg _ _
  calc
    _ ≤ C * r * ∑ i, normalizedL2On U (fun x => u.grad x i) := h z r hr u
    _ ≤ C * r * ∑ _i : Fin d, normalizedL2On U J :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hb i) (mul_nonneg hC.le hr.le)
    _ = C * r * ((d : ℝ) * normalizedL2On U J) := by simp
    _ ≤ C * ((d : ℝ) + 1) * r * normalizedL2On U J := by
      rw [show C * ((d : ℝ) + 1) * r * normalizedL2On U J =
        C * r * (((d : ℝ) + 1) * normalizedL2On U J) by ring]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith) hk) (mul_nonneg hC.le hr.le)

end SpontaneousStochasticity.Omit
