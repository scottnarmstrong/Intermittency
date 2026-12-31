module

public import SpontaneousStochasticity.Frozen.Defs.Gaussian.GaussianZeroShellLaw
import SpontaneousStochasticity.Gaussian.Law.Characterization
public import SpontaneousStochasticity.Frozen.Defs.Gaussian.IsShellProfile

/-! Proof of `SpontaneousStochasticity.Gaussian.isGaussianZeroShellLaw_gaussianZeroShellLaw`. -/

public section

namespace SpontaneousStochasticity.Provider

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Gaussian

theorem isGaussianZeroShellLaw_gaussianZeroShellLaw {d : ℕ} {psi : Vec d → ℝ}
    (hpsi : IsShellProfile d psi) (a : ℝ) :
    IsGaussianZeroShellLaw d a psi (gaussianZeroShellLaw d a psi) := by
  rw [Gaussian.gaussianZeroShellLaw_eq_map hpsi a]
  exact Gaussian.isGaussianZeroShellLaw_map_field hpsi a

end SpontaneousStochasticity.Provider
