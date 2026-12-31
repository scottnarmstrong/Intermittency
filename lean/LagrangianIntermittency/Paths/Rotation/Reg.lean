module

public import AnomalousScaling.Prelim.Pullback.Environment
public import SpontaneousStochasticity.Model.OmegaReg.BallBounds

/-!
# The rotated sample `ω^R` stays regular (*Lagrangian intermittency*, Lemma 7.2, first sentence)

Source: `sections/07-diffusion.tex:15` ("Rotations preserve the balls centred at the origin and
change the norms of the derivatives of a shell by at most a factor `C(d)`").  For `R ∈ O(d)` the
sample `ω^R = (Rᵗ j_k(R ·) R)_k` is AZ's `envPull R 0 ω`; we show that it belongs to `Ω_reg` when
`ω` does (the constant is `d⁴` times that of `ω`).
-/

public section

open Homogenization Homogenization.Book.Ch02 Algsuperdiff.Frozen.Assumptions
open SpontaneousStochasticity SpontaneousStochasticity.Model AnomalousScaling
open scoped Matrix.Norms.Elementwise

namespace LagrangianIntermittency.Paths

variable {d : ℕ} {R : Mat d}

private theorem entry_le (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (i j : Fin d) :
    |R i j| ≤ 1 := by
  simpa only [Real.norm_eq_abs] using entry_norm_bound_of_unitary hR i j

private theorem norm_conj_le (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (M : Mat d) :
    ‖matTranspose R * M * R‖ ≤ (d : ℝ) ^ 2 * ‖M‖ := by
  refine (Matrix.norm_le_iff (by positivity)).2 fun i j => ?_
  have hM (a b : Fin d) : |M a b| ≤ ‖M‖ := by
    simpa only [Real.norm_eq_abs] using Matrix.norm_entry_le_entrywise_sup_norm M (i := a) (j := b)
  have hb (b : Fin d) : |(matTranspose R * M) i b| ≤ d * ‖M‖ := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a, |matTranspose R i a * M a b| ≤ ∑ _a : Fin d, ‖M‖ :=
          Finset.sum_le_sum fun a _ => by
            rw [abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (entry_le hR a i) |>.trans (hM a b)
      _ = d * ‖M‖ := by simp
  rw [Real.norm_eq_abs, Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ b, |(matTranspose R * M) i b * R b j| ≤ ∑ _b : Fin d, (d : ℝ) * ‖M‖ :=
        Finset.sum_le_sum fun b _ => by
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (entry_le hR b j)).trans (hb b)
    _ = d ^ 2 * ‖M‖ := by simp; ring

private theorem norm_mulVec_le (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (v : Vec d) :
    ‖matVecMul R v‖ ≤ d * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  change ‖∑ j, R i j * v j‖ ≤ _
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |R i j * v j| ≤ ∑ _j : Fin d, ‖v‖ :=
        Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (entry_le hR i j)).trans
            (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j)
    _ = d * ‖v‖ := by simp

private theorem norm_rotD_le (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (D : Vec d →L[ℝ] Mat d) :
    ‖ShellField.rotateDerivativeMap R D‖ ≤ (d : ℝ) ^ 3 * ‖D‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖matTranspose R * D (matVecMul R v) * R‖ ≤ _
  calc _ ≤ (d : ℝ) ^ 2 * ‖D (matVecMul R v)‖ := norm_conj_le hR _
    _ ≤ (d : ℝ) ^ 2 * (‖D‖ * ‖matVecMul R v‖) := by
        gcongr; exact D.le_opNorm _
    _ ≤ (d : ℝ) ^ 2 * (‖D‖ * (d * ‖v‖)) := by
        gcongr; exact norm_mulVec_le hR v
    _ = _ := by ring

private theorem norm_rotH_le (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (H : Vec d →L[ℝ] (Vec d →L[ℝ] Mat d)) :
    ‖ShellField.rotateSecondDerivativeMap R H‖ ≤ (d : ℝ) ^ 4 * ‖H‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖ShellField.rotateDerivativeMap R (H (matVecMul R v))‖ ≤ _
  calc _ ≤ (d : ℝ) ^ 3 * ‖H (matVecMul R v)‖ := norm_rotD_le hR _
    _ ≤ (d : ℝ) ^ 3 * (‖H‖ * ‖matVecMul R v‖) := by
        gcongr; exact H.le_opNorm _
    _ ≤ (d : ℝ) ^ 3 * (‖H‖ * (d * ‖v‖)) := by
        gcongr; exact norm_mulVec_le hR v
    _ = _ := by ring

theorem envPull_zero_apply (R : Mat d) (ω : ℤ → ShellField d) (n : ℤ) (x : Vec d) :
    envPull R 0 ω n x = matTranspose R * ω n (matVecMul R x) * R := by
  rw [envPull, shellPull, ShellField.translate_zero]; rfl

theorem envPull_zero_deriv (R : Mat d) (ω : ℤ → ShellField d) (n : ℤ) (x : Vec d) :
    (envPull R 0 ω n).deriv x =
      ShellField.rotateDerivativeMap R ((ω n).deriv (matVecMul R x)) := by
  rw [envPull, shellPull, ShellField.translate_zero]; rfl

theorem envPull_zero_secondDeriv (R : Mat d) (ω : ℤ → ShellField d) (n : ℤ) (x : Vec d) :
    (envPull R 0 ω n).secondDeriv x =
      ShellField.rotateSecondDerivativeMap R ((ω n).secondDeriv (matVecMul R x)) := by
  rw [envPull, shellPull, ShellField.translate_zero]; rfl

/-- **Lemma 7.2, first assertion** (07:15): `ω^R ∈ Ω_reg` for `ω ∈ Ω_reg` and `R ∈ O(d)`. -/
theorem envPull_zero_mem_omegaReg {γ : ℝ} {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ)
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) : envPull R 0 ω ∈ OmegaReg d γ := by
  obtain ⟨C, hC, h⟩ := omegaReg_iff_bounds.1 hω
  set K : ℝ := (max 1 (d : ℝ)) ^ 4 with hK
  have hm : (d : ℝ) ≤ max 1 (d : ℝ) := le_max_right _ _
  have hm1 : (1 : ℝ) ≤ max 1 (d : ℝ) := le_max_left _ _
  have hp (i : ℕ) (hi : i ≤ 4) : (d : ℝ) ^ i ≤ K := by
    calc (d : ℝ) ^ i ≤ (max 1 (d : ℝ)) ^ i := pow_le_pow_left₀ (Nat.cast_nonneg _) hm i
      _ ≤ K := pow_le_pow_right₀ hm1 hi
  refine omegaReg_iff_bounds.2 ⟨K * C, by positivity, fun k n x hx => ?_⟩
  obtain ⟨h0, h1, h2⟩ := h k n (matVecMul R x)
    (by rwa [vecNorm_matVecMul_orthogonal hR])
  have w (i : ℕ) := omegaRegWeight_nonneg γ k n i
  refine ⟨?_, ?_, ?_⟩
  · rw [envPull_zero_apply]
    calc _ ≤ (d : ℝ) ^ 2 * ‖ω n (matVecMul R x)‖ := norm_conj_le hR _
      _ ≤ K * (C * omegaRegWeight γ k n 0) := by
          gcongr
          · exact hp 2 (by norm_num)
      _ = _ := by ring
  · rw [envPull_zero_deriv]
    calc _ ≤ (d : ℝ) ^ 3 * ‖(ω n).deriv (matVecMul R x)‖ := norm_rotD_le hR _
      _ ≤ K * (C * omegaRegWeight γ k n 1) := by
          gcongr
          · exact hp 3 (by norm_num)
      _ = _ := by ring
  · rw [envPull_zero_secondDeriv]
    calc _ ≤ (d : ℝ) ^ 4 * ‖(ω n).secondDeriv (matVecMul R x)‖ := norm_rotH_le hR _
      _ ≤ K * (C * omegaRegWeight γ k n 2) := by
          gcongr
          · exact hp 4 le_rfl
      _ = _ := by ring

end LagrangianIntermittency.Paths
