module

public import IntermittentField.Frozen.Defs.cubeError
import IntermittentField.Frozen.localComparison_mean_gradient
import AnomalousScaling.Prelim.Compare.FaceGeometry
import LagrangianIntermittency.Cubes.Local.Shift

/-! Proof of `LagrangianIntermittency.sigmaBar_mul_mean_grad_sq_le` (Lemma 4.1(a), `01-statements.tex:467`):
*The intermittent field*'s mean-gradient comparison (Lemma 8.1(4)) at index `1/8` and `σ = σ̄_k`, for the
shifted field. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

noncomputable section

variable {d : ℕ}

theorem sigmaBar_mul_mean_grad_sq_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℝ) (M : ABKModel d)
    (_hM : IsShellModel M γ cstar) (_hRot : IsRotationInvariant M) (m : ℤ) (z : Vec d) (k : ℤ)
    (_hkm : k ≤ m) (ω : ℤ → ShellField d) (u : H1Function (cube z k))
    (hu : IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z k) u 0) :
    haveI : NeZero d := ⟨by omega⟩
    let E := cubeError M m z k (1 / 8) ω
    sigmaBar M k * vecNormSq (volumeAverageVec (cube z k) u.grad) ≤
      (1 + Real.sqrt 2 * E + 2 * E ^ 2) *
        (M.nu * volumeAverage (cube z k) fun x ↦ vecNormSq (u.grad x)) := by
  have : NeZero d := ⟨by omega⟩
  intro E
  obtain ⟨hb, hsym, hw⟩ := licube_shift_solution M m z k ω u hu
  have hσ : 0 < sigmaBar M k := (Annealed.sigmaBar M k).2
  have hs := localComparison_mean_gradient d hd z k _ hb M.nu M.nu_pos hsym _ hσ u hw (1 / 8)
    (by norm_num)
  change _ ≤ (1 + Real.sqrt 2 * E + 2 * E ^ 2) * _ at hs
  have hD : 0 ≤ volumeAverage (cube z k) fun x ↦ vecNormSq (u.grad x) :=
    compare_average_nonneg fun _ ↦ vecNormSq_nonneg _
  rw [Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq, mul_pow, mul_pow, inv_pow,
    Real.sq_sqrt hσ.le, Real.sq_sqrt M.nu_pos.le, Real.sq_sqrt hD] at hs
  have hK : 0 ≤ 1 + Real.sqrt 2 * E + 2 * E ^ 2 := by
    have := homogErrorS_nonneg (d := d) (s := 1 / 8) (by norm_num) 1 z k
      (fun p ↦ coeffField M.nu m ω p - Root.rootCutoffShift M.nu 1 z k m ω) (sigmaBar M k)
    have h2 := Real.sqrt_nonneg 2
    change 0 ≤ E at this
    positivity
  calc _ ≤ sigmaBar M k * ((1 + Real.sqrt 2 * E + 2 * E ^ 2) *
        ((sigmaBar M k)⁻¹ * (M.nu * volumeAverage (cube z k) fun x ↦ vecNormSq (u.grad x)))) :=
        mul_le_mul_of_nonneg_left hs hσ.le
    _ = _ := by field_simp

end

end LagrangianIntermittency.Provider
