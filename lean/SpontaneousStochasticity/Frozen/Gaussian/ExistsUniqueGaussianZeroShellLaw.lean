module

import SpontaneousStochasticity.Provider.Gaussian.ExistsUniqueGaussianZeroShellLaw
public import SpontaneousStochasticity.Frozen.Defs.Gaussian.IsShellProfile
public import SpontaneousStochasticity.Frozen.Defs.Gaussian.IsGaussianZeroShellLaw

/-! # Gaussian shell example -/

public section
set_option autoImplicit false
namespace SpontaneousStochasticity.Gaussian
open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory
open scoped ContDiff

/-- Existence and uniqueness of the Gaussian zero-shell law. -/
theorem existsUnique_gaussianZeroShellLaw {d : ℕ} {psi : Vec d → ℝ}
    (hpsi : IsShellProfile d psi) (a : ℝ) :
    ∃! mu : ProbabilityMeasure (ShellField d), IsGaussianZeroShellLaw d a psi mu :=
  by exact SpontaneousStochasticity.Provider.existsUnique_gaussianZeroShellLaw hpsi a

end SpontaneousStochasticity.Gaussian
