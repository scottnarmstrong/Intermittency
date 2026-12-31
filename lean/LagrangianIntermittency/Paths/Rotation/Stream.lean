module

public import LagrangianIntermittency.Paths.Rotation.Reg
public import LagrangianIntermittency.Frozen.truncateShells_mem_omegaReg
public import SpontaneousStochasticity.Frozen.Defs.AnchoredStream

/-!
# The anchored stream of the rotated truncated sample (*Lagrangian intermittency*, Lemma 7.2, second sentence)

Source: `sections/07-diffusion.tex:15`: "as `R` fixes the origin, if `k̃` is the anchored stream of
`ω^{(m)}`, then that of `(ω^R)^{(m)}` is `Rᵗ k̃(R ·) R`".
-/

public section

open Homogenization Algsuperdiff.Frozen.Assumptions SpontaneousStochasticity AnomalousScaling
open scoped Matrix.Norms.Elementwise

namespace LagrangianIntermittency.Paths

variable {d : ℕ} {R : Mat d}

/-- Truncation of the shells commutes with the rotation of the sample. -/
theorem truncateShells_envPull_zero (R : Mat d) (m : ℤ) (ω : ℤ → ShellField d) :
    truncateShells m (envPull R 0 ω) = envPull R 0 (truncateShells m ω) := by
  funext k
  by_cases hk : k ≤ m
  · simp [truncateShells, hk, envPull]
  · simp only [truncateShells, hk, ↓reduceIte, envPull, shellPull, ShellField.translate_zero]
    refine ShellField.ext fun x => ?_
    change (0 : Mat d) = matTranspose R * (0 : Mat d) * R
    simp

private theorem conj_conj {R : Mat d} (h : matTranspose R * R = 1) (M : Mat d) :
    matTranspose R * (R * M * matTranspose R) * R = M := by
  calc _ = (matTranspose R * R) * M * (matTranspose R * R) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [h, Matrix.one_mul, Matrix.mul_one]

/-- Conjugation by an orthogonal matrix as a continuous linear equivalence of `Mat d`. -/
private noncomputable def conjEquiv (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    Mat d ≃L[ℝ] Mat d :=
  LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofLinearMap (ShellField.conjugateLinearMap R)
      (ShellField.conjugateLinearMap (matTranspose R))
      (LinearMap.ext fun M => conj_conj (orthogonal_transpose_mul hR) M)
      (LinearMap.ext fun M => conj_conj (orthogonal_transpose_mul (orthogonal_transpose_mem hR)) M))

/-- The anchored stream of the rotated sample `ω^R` is `Rᵗ k̃(R ·) R` (07:15, `R` fixes `0`). -/
theorem anchoredStream_envPull_zero {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (j : OmegaReg d γ)
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) :
    anchoredStream hγ ⟨envPull R 0 j.1, envPull_zero_mem_omegaReg j.2 hR⟩ x =
      matTranspose R * anchoredStream hγ j (matVecMul R x) * R := by
  have he (M : Mat d) : conjEquiv hR M = matTranspose R * M * R := rfl
  have h0 : matVecMul R (0 : Vec d) = 0 := Matrix.mulVec_zero R
  rw [← he, anchoredStream, anchoredStream, map_add, ContinuousLinearEquiv.map_tsum,
    ContinuousLinearEquiv.map_tsum]
  simp only [he]
  congr 2 <;> funext m <;> simp only [envPull_zero_apply, h0, Matrix.mul_sub, Matrix.sub_mul]

/-- Lemma 7.2 (07:15): the anchored stream of `(ω^R)^{(m)}` is `Rᵗ k̃(R ·) R`, `k̃` that of
`ω^{(m)}`. -/
theorem anchoredStream_truncateShells_envPull_zero {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m : ℤ)
    {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ)
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) :
    anchoredStream hγ ⟨truncateShells m (envPull R 0 ω),
        truncateShells_mem_omegaReg m (envPull_zero_mem_omegaReg hω hR)⟩ x =
      matTranspose R * anchoredStream hγ ⟨truncateShells m ω, truncateShells_mem_omegaReg m hω⟩
        (matVecMul R x) * R := by
  have h := anchoredStream_envPull_zero hγ ⟨truncateShells m ω, truncateShells_mem_omegaReg m hω⟩
    hR x
  simp only [← truncateShells_envPull_zero] at h
  exact h

end LagrangianIntermittency.Paths
