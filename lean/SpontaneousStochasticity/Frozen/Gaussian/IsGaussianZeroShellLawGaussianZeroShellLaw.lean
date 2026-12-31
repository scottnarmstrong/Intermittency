module

import SpontaneousStochasticity.Provider.Gaussian.IsGaussianZeroShellLawGaussianZeroShellLaw
public import SpontaneousStochasticity.Frozen.Defs.Gaussian.IsShellProfile
public import SpontaneousStochasticity.Frozen.Defs.Gaussian.GaussianZeroShellLaw

/-! # Gaussian shell example -/

public section
set_option autoImplicit false
namespace SpontaneousStochasticity.Gaussian
open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory
open scoped ContDiff

/-- Characterization of `gaussianZeroShellLaw`. -/
theorem isGaussianZeroShellLaw_gaussianZeroShellLaw {d : ℕ} {psi : Vec d → ℝ}
    (hpsi : IsShellProfile d psi) (a : ℝ) :
    IsGaussianZeroShellLaw d a psi (gaussianZeroShellLaw d a psi) :=
  by exact SpontaneousStochasticity.Provider.isGaussianZeroShellLaw_gaussianZeroShellLaw hpsi a

end SpontaneousStochasticity.Gaussian
