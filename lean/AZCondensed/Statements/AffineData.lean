module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import AZCondensed.Frozen.Defs.normalizedSize
public import AZCondensed.Frozen.Defs.homogenizationError
import AZCondensed.Maximal.Elementary2.Affine
import AZCondensed.Prelim.DeGiorgi.DirichletMap
import AZCondensed.Prelim.Necas32.DescendantError

/-! Bounds on the normalized size and affine defect for affine harmonic data. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.ExcessDecay
open DivergenceFormProcess.Form
open scoped ENNReal

namespace AZCondensed

/-- Lemma 6.1. The normalized size is bounded by the slope norm times the square root of the
dimension. The truncated homogenization error controls the affine defect. -/
theorem affine_data_bounds (d : ℕ) (cstar : ℝ) :
    ∃ C > 0, ∃ γ₀ > 0, ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → IsRotationInvariant M → 0 < γ → γ ≤ γ₀ →
      ∀ (y : Vec d) (j : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d),
      let W := cube y j
      let F := harmonicCubeFun M y j ω ξ
      ENNReal.ofReal (oscillationScaled j W F) + sizeDelta M j W 0 ≤
        ENNReal.ofReal (Real.sqrt d * Book.Ch02.vecNorm ξ) ∧
      oscillationScaled j W (fun x ↦ F x - vecDot ξ x) ≤
        C * Book.Ch02.vecNorm ξ *
          min 1 (homogenizationError y j (1 / 16) (coeffField M.nu j ω) (sigmaBar M j)) := by
  exact affine_data_bounds_of_inputs d homogenizationError_subcube_bounds cstar
    dirichlet_map_linear_measurable

end AZCondensed
