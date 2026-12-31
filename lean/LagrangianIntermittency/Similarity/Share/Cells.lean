module

public import LagrangianIntermittency.Frozen.dissipation_eq_sigmaBar_mul_vecDot_energyTensor
public import IntermittentField.Variance.Main.Large

/-! # The observable `Y = ξ·𝕐_Q ξ` of a cell (`04-similarity.tex:119`)

For a cell `Q` of `𝒞_n(□_{m-2})`, `D_Q[ξ]/σ̄_m = ξ·𝕐_Q ξ` (`dissipation_div_sigmaBar_eq`), a quadratic form
of the energy tensor, which is nonnegative and continuous of linear growth in `𝕐_Q`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped Matrix.Norms.Elementwise

namespace LagrangianIntermittency.Share

variable {d : ℕ}

theorem sigmaBar_pos (M : ABKModel d) (m : ℤ) : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2

theorem dissipation_div_sigmaBar_eq (M : ABKModel d) {m n : ℤ} (hn : n + 2 ≤ m) {y : Fin d → ℤ}
    (hy : y ∈ cellIndex d n (m - 2)) (ξ : Vec d) (ω : ℤ → ShellField d) :
    dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M m =
      vecDot ξ (matVecMul (energyTensor M m (cube (latticePt n y) n) ω) ξ) := by
  rw [dissipation_eq_sigmaBar_mul_vecDot_energyTensor M m _ n (crvar2_cell_subset_zero hn hy).2 ξ ω,
    mul_div_cancel_left₀ _ (sigmaBar_pos M m).ne']

theorem dissipation_div_sigmaBar_nonneg (M : ABKModel d) (m : ℤ) (Q : Set (Vec d)) (ξ : Vec d)
    (ω : ℤ → ShellField d) : 0 ≤ dissipation M m Q ξ ω / sigmaBar M m := by
  refine div_nonneg (mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
    (integral_nonneg fun x ↦ mul_nonneg M.nu_pos.le (by
      unfold vecNormSq vecDot
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)))
    (sigmaBar_pos M m).le

theorem continuous_quad (ξ : Vec d) :
    Continuous fun x : Mat d × Mat d ↦ vecDot ξ (matVecMul x.2 ξ) := by
  unfold vecDot matVecMul
  fun_prop

theorem measurable_quad (ξ : Vec d) :
    Measurable fun x : Mat d × Mat d ↦ vecDot ξ (matVecMul x.2 ξ) := by
  unfold vecDot matVecMul
  fun_prop

/-- The growth of `x ↦ ξ·x.2 ξ`, `ξ` a unit vector. -/
theorem quad_growth {ξ : Vec d} (hξ : Book.Ch02.vecNorm ξ = 1) :
    ∃ Cg q : ℝ, ∀ x : Mat d × Mat d, |vecDot ξ (matVecMul x.2 ξ)| ≤ Cg * (1 + ‖x‖ ^ q) := by
  have hξ1 : ∀ i, |ξ i| ≤ 1 := fun i ↦ by
    have h1 : ξ i * ξ i ≤ 1 := by
      calc ξ i * ξ i ≤ ∑ j, ξ j * ξ j :=
            Finset.single_le_sum (f := fun j ↦ ξ j * ξ j) (fun j _ ↦ mul_self_nonneg _)
              (Finset.mem_univ i)
        _ = 1 := by
            have := Book.Ch02.vecNorm_sq_eq_vecNormSq ξ
            rw [hξ] at this
            simpa [vecNormSq, vecDot] using this.symm
    exact abs_le_one_iff_mul_self_le_one.2 h1
  refine ⟨(d : ℝ) ^ 2, 1, fun x ↦ ?_⟩
  have hC : ‖x.2‖ ≤ ‖x‖ := by simpa using norm_snd_le x
  have hrow : ∀ i, |ξ i * ∑ j, x.2 i j * ξ j| ≤ d * ‖x.2‖ := fun i ↦ by
    rw [abs_mul]
    calc |ξ i| * |∑ j, x.2 i j * ξ j| ≤ 1 * ∑ j, ‖x.2‖ := by
          refine mul_le_mul (hξ1 i) ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ ↦ ?_)) (abs_nonneg _) zero_le_one
          rw [abs_mul]
          calc |x.2 i j| * |ξ j| ≤ ‖x.2‖ * 1 :=
                mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm x.2) (hξ1 j) (abs_nonneg _)
                  (norm_nonneg _)
            _ = ‖x.2‖ := mul_one _
      _ = d * ‖x.2‖ := by simp
  unfold vecDot matVecMul
  calc |∑ i, ξ i * ∑ j, x.2 i j * ξ j| ≤ ∑ i, |ξ i * ∑ j, x.2 i j * ξ j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, (d : ℝ) * ‖x.2‖ := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (d : ℝ) ^ 2 * ‖x.2‖ := by simp; ring
    _ ≤ (d : ℝ) ^ 2 * (1 + ‖x‖ ^ (1 : ℝ)) := by
        rw [Real.rpow_one]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end LagrangianIntermittency.Share
