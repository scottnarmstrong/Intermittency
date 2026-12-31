module

public import AZCondensed.Defs.Interface.RestrictionForcing
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.IsNormalizedPair
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import AZCondensed.Frozen.Defs.affineSlope
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
import AZCondensed.Assembly.Startup.Iteration
import AZCondensed.Frozen.homogenization_inputs
import AZCondensed.Maximal.Elementary2.Restriction
import AZCondensed.Prelim.DeGiorgi.DirichletMap
import AZCondensed.Prelim.Necas32.DescendantError

/-! One restriction witness controls the forcing difference, slope and remainder. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form
open scoped ENNReal

namespace AZCondensed

/-- Lemma 6.2. A single random variable gives the forcing, slope and remainder bounds for every
normalized pair on the parent cube, with the stated moment control. -/
theorem exists_restriction_affine_approximation (d : ℕ) (cstar : ℝ) :
    ∃ C > 0, ∀ A : ℝ, 1 ≤ A →
      ∃ γ₀ > 0, ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → IsRotationInvariant M → 0 < γ → γ ≤ γ₀ →
      ∀ (p : ℝ), 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ (q : ℝ), 1 ≤ q → q ≤ A * p →
      ∀ (y z : Vec d) (j i : ℤ), z ∈ cube y (j - 2) →
      blockLength γ ≤ j - i →
      let W := cube y j
      let V := cube z i
      ∃ D : (ℤ → ShellField d) → ℝ,
        Measurable D ∧ (∀ᵐ ω ∂M.P.toMeasure, 1 ≤ D ω) ∧
        (∫⁻ ω, ENNReal.ofReal (D ω) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i))) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ (u : H1Function W) (g : VectorL2 W),
          IsNormalizedPair M j W (coeffField M.nu j ω) u g →
          let ξ := affineSlope z i u.toFun
          let v := harmonicCubeFun M z i ω ξ
          let g' := restrictionForcing M i j V ω u.toFun g
          sizeDelta M i V (g' - (g : Vec d → Vec d)) ≤
            ENNReal.ofReal (Real.sqrt (q * γ) * D ω) ∧
          Book.Ch02.vecNorm ξ ≤ D ω ∧
          ENNReal.ofReal (oscillationScaled i V (u.toFun - v)) + sizeDelta M i V g' ≤
            ENNReal.ofReal (((3 : ℝ) ^ (-((j : ℝ) - i) / 4) + Real.sqrt (q * γ)) * D ω) := by
  refine exists_restriction_affine_approximation_of_inputs d cstar
    homogenizationError_subcube_bounds dirichlet_map_linear_measurable
    Assembly.startup_forced_partition_comparison ?_
  intro hd
  obtain ⟨J, hJ, H⟩ := homogenization_inputs d hd
  refine ⟨J, hJ, fun c hc hc' ↦ ?_⟩
  obtain ⟨C, γ₀, hC, hγ₀, hquarter, H⟩ := H c ⟨hc, hc'⟩
  exact ⟨C, γ₀, hC, hγ₀, hquarter, fun γ hγ hsmall M hs hr z m L q hq hq' ↦
    let h := H γ hγ hsmall M hs hr z m L q hq hq'
    ⟨h.2.2.1, h.2.2.2.1⟩⟩

end AZCondensed
