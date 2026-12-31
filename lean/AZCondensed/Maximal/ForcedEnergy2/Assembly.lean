module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.normalizedSize
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.coeffField
public import AZCondensed.Frozen.Defs.cube
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import AZCondensed.Frozen.homogenization_inputs
import AZCondensed.Local.Iteration.Assembly
import AZCondensed.Local.OneCube.Caccioppoli
import AZCondensed.Local.OneCube.PartitionComparison
import AZCondensed.Local.OneCube.RotatedChain
import AZCondensed.Maximal.Elementary.Maximum
import AZCondensed.Maximal.Elementary2.AffineInputs
import AZCondensed.Maximal.ForcedEnergy.Moments
import AZCondensed.Model.Basic.Domains
import AZCondensed.Prelim.DeGiorgi.AtomPartition
import AZCondensed.Prelim.Necas3.DualOsc
import AZCondensed.Prelim.Necas3.Pairing
import AZCondensed.Prelim.Necas32.DescendantError

/-! # The forced gradient estimate for the two-level comparison -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Maximal

/-- Equation (7.3). The interior gradient's order-`4q/3` moment is controlled by the outer
normalized size's order-`2q` moment. -/
theorem forced_energy (d : ℕ) (hd : 2 ≤ d) (J₀ : ℕ) (hJ₀ : 64 ≤ J₀) :
    ∀ J : ℕ, J₀ ≤ J → ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z x : Vec d) (m j : ℤ), x ∈ cube z (m - 2) →
    3 ≤ m - j → ((m - j : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
    ∀ (U : (ℤ → ShellField d) → H1Function (cube z m)) (g : (ℤ → ShellField d) → VectorL2 (cube z m)),
    (∀ᵐ ω ∂M.P.toMeasure, IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z m) (U ω) (g ω)) →
    ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
    ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M j)) *
        (∫⁻ ω, (ENNReal.ofReal (vectorNormalizedL2On (cube x j) (U ω).grad)) ^ (4 * q / 3)
          ∂M.P.toMeasure) ^ (3 / (4 * q)) ≤
      ENNReal.ofReal C *
        (∫⁻ ω, (normalizedSize M m (cube z m) (U ω) (g ω)) ^ (2 * q) ∂M.P.toMeasure) ^ (1 / (2 * q)) := by
  refine interior_forced_gradient_lower_moment_le_of_inputs d hd J₀ hJ₀ ?_ ?_
  · intro n _
    refine oscillation_iteration_le_of_inputs n (forced_caccioppoli_on_cube n)
      homogenizationError_subcube_bounds ?_ (nested_rotCube_oscillation_excess_le n)
    let Q (z : Vec n) (m : ℤ) : Book.Ch02.Domain n :=
      ⟨cube z m, affine_cube_domain z m, (Model.cube_isDomain z m).2.2⟩
    exact forced_partition_comparison_of_inputs
      (fun z m ↦ affine_flux_response_bound (Q z m))
      affine_homogenization_error_hasSum (Necas.exists_abs_poisson_pairing_le n)
      (fun z m a ha ν σ hν hσ hsym I _ P hP hdisj hcover ↦
        (Prelim.homogenizationAtom_partition_le z m a ha ν σ hν hσ hsym I P hP hdisj hcover).1)
      homogenizationError_subcube_bounds (Necas.exists_poisson_l2_le_besov n)
  · intro n hn
    obtain ⟨J, hJ, H⟩ := AZCondensed.homogenization_inputs n hn
    refine ⟨J, hJ, fun c hc hcmax ↦ ?_⟩
    obtain ⟨C, γ₀, hC, hγ₀, hquarter, H⟩ := H c ⟨hc, hcmax⟩
    refine ⟨C, γ₀, hC, hγ₀, hquarter, fun γ hγ hsmall M hs hr z m L q hq hqmax ↦ ?_⟩
    have h := H γ hγ hsmall M hs hr z m L q hq hqmax
    exact ⟨h.2.2.1, h.2.2.2.1⟩

end AZCondensed.Maximal
