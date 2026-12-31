module

public import SpontaneousStochasticity.Frozen.Defs.ShellLaw
public import SpontaneousStochasticity.Frozen.Defs.Gaussian.IsShellProfile
public import SpontaneousStochasticity.Frozen.Defs.Gaussian.GaussianCstar
public import SpontaneousStochasticity.Frozen.Defs.Gaussian.GaussianShellLaw
import SpontaneousStochasticity.Gaussian.Sequence.Law
import SpontaneousStochasticity.Gaussian.Stationarity.J1
import SpontaneousStochasticity.Gaussian.Tail.J2
import SpontaneousStochasticity.Gaussian.Symmetry.Law
import SpontaneousStochasticity.Gaussian.Nondeg.J4.Energy

/-! # The standing assumptions for the Gaussian shell law -/

public section

namespace SpontaneousStochasticity.Gaussian

open Homogenization

/-- Gaussian shells with an admissible profile satisfy J0–J4 for sufficiently small amplitudes,
with the prescribed Gaussian value of the disorder constant. -/
theorem shellLaw_gaussianShellLaw_of_profile (d : ℕ) (hd : 2 ≤ d) (psi : Vec d → ℝ)
    (hpsi : IsShellProfile d psi) :
    ∃ a0 : ℝ, 0 < a0 ∧ ∀ a : ℝ, 0 < a → a ≤ a0 →
      ∀ gamma : ℝ, 0 < gamma → gamma ≤ (1 : ℝ) / 4 →
        ShellLaw d gamma (gaussianCstar d a psi) (gaussianShellLaw d gamma a psi) := by
  refine ⟨gaussianAmplitudeThreshold d psi, gaussianAmplitudeThreshold_pos hpsi, ?_⟩
  intro a ha ha0 gamma hgamma hgamma_le
  have hPrefix := shellLawPrefix_shellSequenceLawOf hd hgamma hgamma_le
    (gaussianZeroShellLaw d a psi)
  have hJ1 := shellLawJ1_gaussianShellLaw hpsi a gamma
  have hJ2 := shellLawJ2_gaussianShellLaw hpsi ha ha0 gamma
  have hJ3 := shellLawJ3_gaussianShellLaw hpsi a gamma
  have hJ4 := shellLawJ4_gaussianShellLaw hpsi hd ha.ne' gamma hJ1 hJ2
  refine ⟨hPrefix, hJ1, hJ2, hJ3, hJ4, ?_⟩
  exact cstar_gaussianShellLaw hpsi ha.ne' gamma _ rfl

end SpontaneousStochasticity.Gaussian
