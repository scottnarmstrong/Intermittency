module

public import IntermittentField.Frozen.Defs.cubeError
public import IntermittentField.Frozen.localComparison_caccioppoli
import AnomalousScaling.Prelim.Compare.FaceGeometry
import LagrangianIntermittency.Cubes.Local.Shift

/-! Proof of `LagrangianIntermittency.dissipation_inner_le_oscillation` (Lemma 4.1(b),
`01-statements.tex:468`): *The intermittent field*'s Caccioppoli inequality (Lemma 8.1(1)) for the
shifted field with `σ = σ̄_k`, squared. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

noncomputable section

variable {d : ℕ}

theorem dissipation_inner_le_oscillation (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ γ : ℝ, ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (m : ℤ) (z : Vec d) (k : ℤ), k ≤ m → ∀ (ω : ℤ → ShellField d) (u : H1Function (cube z k)),
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z k) u 0 →
      haveI : NeZero d := ⟨by omega⟩
      M.nu * volumeAverage (cube z (k - 2)) (fun x ↦ vecNormSq (u.grad x)) ≤
        C * sigmaBar M k * (1 + cubeError M m z k (1 / 8) ω) ^ 4 *
          cubeOscillation (cube z k) k u.toFun ^ 2 := by
  obtain ⟨C₀, hC₀⟩ := localComparison_caccioppoli d hd
  refine ⟨max 1 (C₀ ^ 2), le_max_left _ _, fun γ M _ _ m z k _ ω u hu ↦ ?_⟩
  have : NeZero d := ⟨by omega⟩
  obtain ⟨hb, hsym, hw⟩ := licube_shift_solution M m z k ω u hu
  have hσ : 0 < sigmaBar M k := (Annealed.sigmaBar M k).2
  have hc := hC₀ z k _ hb M.nu M.nu_pos hsym _ hσ u hw
  change _ ≤ C₀ * (1 + cubeError M m z k (1 / 8) ω) ^ 2 * _ at hc
  set A := volumeAverage (cube z (k - 2)) fun x ↦ vecNormSq (u.grad x)
  have hA : 0 ≤ A := compare_average_nonneg fun _ ↦ vecNormSq_nonneg _
  have h2 := pow_le_pow_left₀ (by positivity) hc 2
  rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hσ.le, Real.sq_sqrt M.nu_pos.le, Real.sq_sqrt hA]
    at h2
  have h3 : M.nu * A ≤ sigmaBar M k * ((C₀ * (1 + cubeError M m z k (1 / 8) ω) ^ 2 *
      cubeOscillation (cube z k) k u.toFun) ^ 2) := by
    calc _ = sigmaBar M k * ((sigmaBar M k)⁻¹ * (M.nu * A)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hσ.le
  refine h3.trans ?_
  have hp : 0 ≤ sigmaBar M k * ((1 + cubeError M m z k (1 / 8) ω) ^ 4 *
      cubeOscillation (cube z k) k u.toFun ^ 2) := by positivity
  calc _ = C₀ ^ 2 * (sigmaBar M k * ((1 + cubeError M m z k (1 / 8) ω) ^ 4 *
        cubeOscillation (cube z k) k u.toFun ^ 2)) := by ring
    _ ≤ max 1 (C₀ ^ 2) * _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hp
    _ = _ := by ring

end

end LagrangianIntermittency.Provider
