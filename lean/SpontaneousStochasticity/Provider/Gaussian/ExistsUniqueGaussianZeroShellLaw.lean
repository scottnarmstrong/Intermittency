module

public import SpontaneousStochasticity.Frozen.Defs.Gaussian.IsGaussianZeroShellLaw
import SpontaneousStochasticity.Gaussian.Law.Characterization
public import SpontaneousStochasticity.Frozen.Defs.Gaussian.IsShellProfile

/-! Proof of `SpontaneousStochasticity.Gaussian.existsUnique_gaussianZeroShellLaw`. -/

public section

namespace SpontaneousStochasticity.Provider

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Gaussian

theorem existsUnique_gaussianZeroShellLaw {d : ℕ} {psi : Vec d → ℝ}
    (hpsi : IsShellProfile d psi) (a : ℝ) :
    ∃! mu : ProbabilityMeasure (ShellField d), IsGaussianZeroShellLaw d a psi mu := by
  have hmap := Gaussian.isGaussianZeroShellLaw_map_field hpsi a
  exact ⟨_, hmap, fun _ h => Gaussian.isGaussianZeroShellLaw_unique h hmap⟩

end SpontaneousStochasticity.Provider
