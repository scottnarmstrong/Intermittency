module

public import SpontaneousStochasticity.Frozen.Defs.ShellLaw
public import SpontaneousStochasticity.Frozen.Defs.Gaussian.IsShellProfile
public import SpontaneousStochasticity.Frozen.Defs.Gaussian.GaussianCstar
public import SpontaneousStochasticity.Frozen.Defs.Gaussian.GaussianShellLaw
import SpontaneousStochasticity.Gaussian.Example.ShellLaw

/-! Proof of the standing assumptions of the Gaussian shell law. -/

public section

namespace SpontaneousStochasticity.Provider

open Gaussian Homogenization

theorem shellLaw_gaussianShellLaw (d : ℕ) (hd : 2 ≤ d) (psi : Vec d → ℝ)
    (hpsi : IsShellProfile d psi) :
    ∃ a0 : ℝ, 0 < a0 ∧ ∀ a : ℝ, 0 < a → a ≤ a0 →
      ∀ gamma : ℝ, 0 < gamma → gamma ≤ (1 : ℝ) / 4 →
        ShellLaw d gamma (gaussianCstar d a psi) (gaussianShellLaw d gamma a psi) :=
  Gaussian.shellLaw_gaussianShellLaw_of_profile d hd psi hpsi

end SpontaneousStochasticity.Provider
