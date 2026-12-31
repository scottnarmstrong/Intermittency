module

public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
import LagrangianIntermittency.Process.Duality.Axis
import LagrangianIntermittency.Process.Rotation.Path
import LagrangianIntermittency.Paths.Rotation.Law.Law
import LagrangianIntermittency.Paths.Rotation.Reg

/-! # Proof of `LagrangianIntermittency.cutoffDiffusion_duality`

`sections/01-statements.tex:507-510` (Proposition 4.4(c), `e.process.duality`), proof
`sections/07-diffusion.tex:28-32`. On `U = R V` the starting point is changed to `x = R y`; the law
of `Rᵗ ∘ X` under `𝖯^{Ry}_{±ω}` is `𝖯^y_{±ω^R}` and `X` stays in `U` exactly when `Rᵗ ∘ X` stays in
`V`, so the identity is the duality on the axis-parallel cube `V` for `ω^R`. -/

public section

open MeasureTheory Homogenization MarkovProcess AnomalousScaling SpontaneousStochasticity
  Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Provider

variable {d : ℕ}

/-- `(−ω)^R = −ω^R`. -/
private theorem ljdualb_envPull_negateSequence (R : Mat d) (ω : ℤ → ShellField d) :
    envPull R 0 (ShellField.negateSequence ω) =
      ShellField.negateSequence (envPull R 0 ω) := by
  funext n
  refine ShellField.ext fun x ↦ ?_
  simp only [Paths.envPull_zero_apply, ShellField.negateSequence_apply, ShellField.negate_apply,
    Matrix.mul_neg, Matrix.neg_mul]

theorem cutoffDiffusion_duality (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (M : ABKModel d) (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (φ ψ : Vec d → ℝ≥0∞) (hφ : Measurable φ) (hψ : Measurable ψ) (t : ℝ≥0) :
    let U : Set (Vec d) := matVecMul R '' openCube z r
    let alive : Set (ContinuousPath (Vec d)) := {p | (t : ℝ≥0∞) < ContinuousPath.exitTime U p}
    ∫⁻ x in U, ψ x * ∫⁻ p, alive.indicator (fun p ↦ φ (p t)) p
        ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure =
      ∫⁻ x in U, φ x * ∫⁻ p, alive.indicator (fun p ↦ ψ (p t)) p
        ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m (ShellField.negateSequence ω) x).toMeasure := by
  intro U alive
  set ν : {v : ℝ // 0 < v} := ⟨M.nu, M.nu_pos⟩
  have key : ∀ (σ : ℤ → ShellField d) (f : Vec d → ℝ≥0∞) (y : Vec d),
      ∫⁻ p, alive.indicator (fun p ↦ f (p t)) p
          ∂(cutoffDiffusion hd hγ ν m σ (matVecMul R y)).toMeasure =
        ∫⁻ q, {q : ContinuousPath (Vec d) |
              (t : ℝ≥0∞) < ContinuousPath.exitTime (openCube z r) q}.indicator
            (fun q ↦ f (matVecMul R (q t))) q
          ∂(cutoffDiffusion hd hγ ν m (envPull R 0 σ) y).toMeasure := by
    intro σ f y
    have h := Paths.cutoffDiffusion_rotation hd hγ ν m hR σ (matVecMul R y)
    rw [matVecMul_transpose_matVecMul hR] at h
    rw [← h]
    change _ = ∫⁻ q, _ ∂(cutoffDiffusion hd hγ ν m σ (matVecMul R y)).toMeasure.map
      (Paths.rotPath R)
    rw [← Process.ljrot_lintegral_comp_rotPath hR]
    refine lintegral_congr fun p ↦ ?_
    have hp : p ∈ alive ↔ Paths.rotPath R p ∈ {q : ContinuousPath (Vec d) |
        (t : ℝ≥0∞) < ContinuousPath.exitTime (openCube z r) q} := by
      change (t : ℝ≥0∞) < ContinuousPath.exitTime U p ↔ _
      rw [Process.ljrot_exitTime hR]
      rfl
    have hf : f (matVecMul R (Paths.rotPath R p t)) = f (p t) := by
      rw [Paths.rotPath_apply, matVecMul_matVecMul_transpose hR]
    classical
    simp only [Set.indicator_apply, hp, hf]
  have hR' : Measurable (matVecMul R) :=
    (Matrix.mulVecLin R).continuous_of_finiteDimensional.measurable
  rw [Process.ljrot_lintegral_image hR, Process.ljrot_lintegral_image hR]
  simp only [key, ljdualb_envPull_negateSequence]
  exact Process.ljdual_axis hd hγ M m (Paths.envPull_zero_mem_omegaReg hω hR) z hr
    (fun y ↦ φ (matVecMul R y)) (fun y ↦ ψ (matVecMul R y)) (hφ.comp hR') (hψ.comp hR') t

end LagrangianIntermittency.Provider
