module

public import AZCondensed.Frozen.Defs.coeffField
public import AZCondensed.Frozen.Defs.coarseShellAverage
public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Frozen.Defs.normalizedSize
public import Algsuperdiff.Section4.Support.AffineExcess
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
import AZCondensed.Assembly.Startup.Iteration
import AZCondensed.Local.Iteration.Assembly
import AZCondensed.Local.OneCube.Caccioppoli
import AZCondensed.Local.OneCube.RotatedChain
import AZCondensed.Prelim.Necas32.DescendantError

/-! Weighted affine excess and oscillation bounds on concentric cubes. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal BigOperators

namespace AZCondensed

/-- Lemma 3.7. The scalar diffusivity bounds give a weighted affine excess estimate and control the
growth of oscillation down the concentric chain. -/
theorem affine_excess_on_concentric_cubes (d : ℕ) [NeZero d] :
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
    affineExcessScaled i (cube x i) u.toFun ≤
      C * (3 : ℝ) ^ (-(b - i)) * affineExcessScaled b (cube x b) u.toFun +
      C * (3 : ℝ) ^ (-((b : ℝ) - i) / 4) * (sizeDelta M b (cube x b) g).toReal +
      C * ∑ j ∈ Finset.Ioc i b, (3 : ℝ) ^ (-(j - i)) * eps j *
        oscillationScaled j (cube x j) u.toFun ∧
    oscillationScaled i (cube x i) u.toFun ≤
      C * (normalizedSize M b (cube x b) u g).toReal *
        Real.exp (C * ∑ j ∈ Finset.Ioc i b, eps j) := by
  exact affine_excess_on_concentric_cubes_of_inputs d (forced_caccioppoli_on_cube d)
    homogenizationError_subcube_bounds (Assembly.startup_forced_partition_comparison d)
    (nested_rotCube_oscillation_excess_le d)

end AZCondensed
