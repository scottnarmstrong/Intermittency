module

import SpontaneousStochasticity.Provider.Gaussian.ShellLawGaussianShellLaw
public import SpontaneousStochasticity.Frozen.Defs.ShellLaw
public import SpontaneousStochasticity.Frozen.Defs.Gaussian.IsShellProfile
public import SpontaneousStochasticity.Frozen.Defs.Gaussian.GaussianCstar
public import SpontaneousStochasticity.Frozen.Defs.Gaussian.GaussianShellLaw

/-! # Gaussian shell example -/

public section
set_option autoImplicit false
namespace SpontaneousStochasticity.Gaussian
open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory
open scoped ContDiff

/-- The Gaussian example: for every admissible profile and every small amplitude, the Gaussian shells satisfy the
standing shell-law assumptions, with `c* = gaussianCstar d a psi`, for every `gamma ∈ (0, 1/4]`. -/
theorem shellLaw_gaussianShellLaw (d : ℕ) (hd : 2 ≤ d) (psi : Vec d → ℝ)
    (hpsi : IsShellProfile d psi) :
    ∃ a0 : ℝ, 0 < a0 ∧ ∀ a : ℝ, 0 < a → a ≤ a0 →
      ∀ gamma : ℝ, 0 < gamma → gamma ≤ (1 : ℝ) / 4 →
        ShellLaw d gamma (gaussianCstar d a psi) (gaussianShellLaw d gamma a psi) :=
  by exact SpontaneousStochasticity.Provider.shellLaw_gaussianShellLaw d hd psi hpsi

end SpontaneousStochasticity.Gaussian
