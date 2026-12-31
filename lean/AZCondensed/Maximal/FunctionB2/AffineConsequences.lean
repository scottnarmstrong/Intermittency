module

public import AZCondensed.Maximal.FunctionB.AffineResidual
public import Algsuperdiff.Section4.Support.AffineExcess
import AZCondensed.Maximal.FunctionB.AffineOscillation
import AZCondensed.Maximal.FunctionB.AffineEnergy
import AZCondensed.Maximal.Elementary2.AffineInputs
import AZCondensed.Maximal.Elementary.Maximum
import AZCondensed.Local.OneCube.CellEnergy
import AZCondensed.Local.OneCube.HarmonicComparison
import AZCondensed.Prelim.Necas32.DescendantError
import AZCondensed.Prelim.Necas3.DualOsc
import AZCondensed.Maximal.FunctionB2.RegularityConsequences
import AZCondensed.Local.OneCube.NestedChain
import AZCondensed.Homogenization.Inputs.Diffusivity

/-! Affine gradient moments and oscillation over the local range. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal BigOperators

namespace AZCondensed.Maximal

variable (d : ℕ) [NeZero d] (hd : 2 ≤ d) (J : ℕ) (hJ : 64 ≤ J)
  (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)

variable
    (oscillation_iteration_le : ∀ (d : ℕ) [NeZero d],
    ∃ C : ℝ, 0 < C ∧
    ∀ (M : ABKModel d) (cstar Cscalar : ℝ), 0 < cstar → 0 < Cscalar →
    (∀ j : ℤ,
      |1 - Real.sqrt (M.nu ^ 2 + cstar * M.gamma⁻¹ * (3 : ℝ) ^ (2 * M.gamma * (j : ℝ))) /
        sigmaBar M j| ≤ Cscalar * Real.sqrt M.gamma * |Real.log M.gamma| ∧
      Cscalar * Real.sqrt M.gamma * |Real.log M.gamma| ≤ 1 / 4 ∧
      (sigmaBar M j)⁻¹ * (3 : ℝ) ^ (M.gamma * (j : ℝ)) ≤
        (5 / 4 : ℝ) * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt M.gamma) →
    ∀ (x : Vec d) (b L : ℤ), b ≤ L → ∀ ω : ℤ → ShellField d,
    ∀ (u : H1Function (cube x b)) (g : VectorL2 (cube x b)),
    IsDivFormWeakSolutionOn (coeffField M.nu L ω) (cube x b) u g →
    normalizedSize M b (cube x b) u g < ⊤ →
    ∀ i : ℤ, i ≤ b →
    let eps := fun j ↦ min 1 (homogenizationError x j (1 / 16)
      (fun y ↦ coeffField M.nu L ω y - coarseShellAverage x j L ω) (sigmaBar M j))
    oscillationScaled i (cube x i) u.toFun ≤
      C * (normalizedSize M b (cube x b) u g).toReal *
        Real.exp (C * ∑ j ∈ Finset.Ioc i b, eps j))
    (affine_data_bounds :
    ∃ C > 0, ∃ γ₀ > 0, ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → IsRotationInvariant M → 0 < γ → γ ≤ γ₀ →
      ∀ (y : Vec d) (j : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d),
      let W := cube y j
      let F := harmonicCubeFun M y j ω ξ
      ENNReal.ofReal (oscillationScaled j W F) + sizeDelta M j W 0 ≤
        ENNReal.ofReal (Real.sqrt d * Book.Ch02.vecNorm ξ) ∧
      oscillationScaled j W (fun x ↦ F x - vecDot ξ x) ≤
        C * Book.Ch02.vecNorm ξ *
          min 1 (homogenizationError y j (1 / 16) (coeffField M.nu j ω) (sigmaBar M j)))

variable (e_errors_normalized : ∀ (d : ℕ) (_hd : 2 ≤ d),
    ∃ J : ℕ, 64 ≤ J ∧
    ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m L : ℤ) (q : ℝ), 1 ≤ q → q ≤ 3 * γ⁻¹ →
      AEMeasurable (fun ω ↦ homogenizationError z m (1 / 16)
        (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
        (sigmaBar M (min m L))) M.P.toMeasure ∧
      (∫⁻ ω, (ENNReal.ofReal
        (homogenizationError z m (1 / 16)
          (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
          (sigmaBar M (min m L)))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
        ENNReal.ofReal (C * Real.sqrt (q * γ) *
          ((3 : ℝ) ^ (-((max (m - L) 0 : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ)))

include e_errors_normalized hd hJ hcstar oscillation_iteration_le affine_data_bounds

/-- Section 7 (affine energy). The gradient moment of the affine solution is bounded by the slope
moment, including on the adjacent scales and the whole parent cube. -/
theorem local_affine_gradient_moment_le_of_inputs :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z₀ x : Vec d) (m₀ j : ℤ), 0 ≤ m₀ - j →
    ((m₀ - j : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
    (x ∈ cube z₀ (m₀ - 2) ∧ j < m₀ ∨ x = z₀ ∧ j = m₀) →
    ∀ (η : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → Vec d),
    AEMeasurable η M.P.toMeasure.completion →
    ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
    lintegralRootMoment M.P.toMeasure.completion (4 * q / 3) (fun ω ↦ ENNReal.ofReal
      (Real.sqrt (M.nu / sigmaBar M j) *
        vectorNormalizedL2On (cube x j) (harmonicCubeGrad M z₀ m₀ ω (η ω)))) ≤
      ENNReal.ofReal C * lintegralRootMoment M.P.toMeasure.completion (2 * q)
        (fun ω ↦ ENNReal.ofReal (Book.Ch02.vecNorm (η ω))) := by
  let Q (z : Vec d) (n : ℤ) : Book.Ch02.Domain d :=
    ⟨cube z n, affine_cube_domain z n, (Model.cube_isDomain z n).2.2⟩
  have henergy := affine_dirichlet_cell_energy_of_inputs (fun z n ↦ affine_flux_response_bound (Q z n))
  exact affine_cube_gradient_moment_le_of_inputs d hd J hJ cstar hcstar
    (interior_forced_gradient_moments_le_of_inputs d hd J hJ cstar hcstar oscillation_iteration_le e_errors_normalized)
    affine_data_bounds henergy (sigmaBar_scale_bounds d hd)
    (e_errors_normalized d) homogenizationError_subcube_bounds

/-- Equation (7.4). The gradient and the normalized harmonic residual are controlled by the higher
gradient moment, which is bounded by the affine slope moment. -/
theorem local_affine_gradient_and_residual_le_of_inputs :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ K C γ₀ : ℝ, 1 ≤ K ∧ 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z₀ x : Vec d) (m₀ j : ℤ), 0 ≤ m₀ - j →
    ((m₀ - j : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
    ∀ hx : x ∈ cube z₀ (m₀ - 2) ∧ j < m₀ ∨ x = z₀ ∧ j = m₀,
    let Ω := NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure
    let μ := M.P.toMeasure.completion
    ∀ (η : Ω → Vec d), AEMeasurable η μ →
    ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
    let u := fun ω ↦ harmonicCubeSobolev M z₀ m₀ ω (η ω)
    let v := fun ω ↦ (u ω).restrict (Model.cube_isDomain x j).1 (local_cube_subset_of_centre hx)
    let G := fun ω ↦ ENNReal.ofReal
      (Real.sqrt (M.nu / sigmaBar M j) * vectorNormalizedL2On (cube x j) (u ω).grad)
    let R := fun ω ↦ ENNReal.ofReal (localHarmonicResidual x j (v ω))
    lintegralRootMoment μ q G + lintegralRootMoment μ q R / ENNReal.ofReal (Real.sqrt (q * γ)) ≤
      ENNReal.ofReal K * lintegralRootMoment μ (4 * q / 3) G ∧
    ENNReal.ofReal K * lintegralRootMoment μ (4 * q / 3) G ≤
      ENNReal.ofReal C * lintegralRootMoment μ (2 * q) (fun ω ↦ ENNReal.ofReal (Book.Ch02.vecNorm (η ω))) := by
  let Q (z : Vec d) (n : ℤ) : Book.Ch02.Domain d :=
    ⟨cube z n, affine_cube_domain z n, (Model.cube_isDomain z n).2.2⟩
  have hcomparison := harmonic_replacement_comparison_of_inputs d
    (fun z n ↦ affine_flux_response_bound (Q z n)) affine_homogenization_error_hasSum
    (Necas.exists_poisson_l2_le_besov d)
  exact affine_cube_energy_residual_le_of_inputs d hd J hJ cstar hcstar
    (local_affine_gradient_moment_le_of_inputs d hd J hJ cstar hcstar oscillation_iteration_le
      affine_data_bounds e_errors_normalized)
    hcomparison (e_errors_normalized d)

/-- Equation (7.5). The oscillation from affine data is bounded by the sum of harmonic residuals. -/
theorem local_affine_oscillation_defect_le_of_inputs :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z₀ x : Vec d) (m₀ j : ℤ), 0 ≤ m₀ - j →
    ((m₀ - j : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
    (x ∈ cube z₀ (m₀ - 2) ∧ j < m₀ ∨ x = z₀ ∧ j = m₀) →
    ∀ (η : (ℤ → ShellField d) → Vec d), AEMeasurable η M.P.toMeasure →
    ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
      AEMeasurable (fun ω ↦ Algsuperdiff.Section4.Provider.ExcessDecay.oscillationScaled j (cube x j)
        (fun y ↦ harmonicCubeFun M z₀ m₀ ω (η ω) y - vecDot (η ω) y)) M.P.toMeasure ∧
      (∫⁻ ω, (ENNReal.ofReal
        (Algsuperdiff.Section4.Provider.ExcessDecay.oscillationScaled j (cube x j)
          (fun y ↦ harmonicCubeFun M z₀ m₀ ω (η ω) y - vecDot (η ω) y))) ^ q
        ∂M.P.toMeasure) ^ (1 / q) ≤
      ENNReal.ofReal (C * (1 + ((m₀ - j : ℤ) : ℝ)) * Real.sqrt (q * γ)) *
        (∫⁻ ω, ENNReal.ofReal (Book.Ch02.vecNorm (η ω)) ^ (2 * q)
          ∂M.P.toMeasure) ^ (1 / (2 * q)) := by
  exact affine_solution_oscillation_defect_le_of_inputs d hd J hJ cstar hcstar
    (nested_cube_oscillation_excess_le d)
    (local_affine_gradient_and_residual_le_of_inputs d hd J hJ cstar hcstar oscillation_iteration_le
      affine_data_bounds e_errors_normalized)

end AZCondensed.Maximal
