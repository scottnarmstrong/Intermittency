module

public import IntermittentField.NonVacuity.Model
public import IntermittentField.NonVacuity.Profile
public import IntermittentField.NonVacuity.Range
public import IntermittentField.NonVacuity.Rotation
public import SpontaneousStochasticity.Frozen.Gaussian.ShellLawGaussianShellLaw
import SpontaneousStochasticity.Gaussian.Profile.Autocorr

/-! Proof of `IntermittentField.NonVacuity.exists_shellModel_isRotationInvariant` (non-vacuity of AZ Assumptions
1.1–1.2): SpontaneousStochasticity's Gaussian shell law with the radial profile `radialProfile d`, scaled in amplitude
to the prescribed `c*`; its `ν` is free (`exists_abkModel_of_shellLaw`), point range of dependence is
`pointRangeDependence_of_gaussian` and rotation invariance `isRotationInvariant_of_gaussian`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3 Algsuperdiff.Frozen.Assumptions AnomalousScaling
open SpontaneousStochasticity SpontaneousStochasticity.Gaussian
open IntermittentField.NonVacuity

namespace IntermittentField.Provider.NonVacuity

private theorem gaussianCstar_mul {d : ℕ} (a r : ℝ) (psi : Vec d → ℝ) :
    gaussianCstar d (a * r) psi = gaussianCstar d a psi * r ^ 2 := by
  simp only [gaussianCstar, mul_pow, div_mul_eq_mul_div₀]
  congr 1
  ac_rfl

theorem exists_shellModel_isRotationInvariant (d : ℕ) (hd : 2 ≤ d) :
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 3 / 2 ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ c0 →
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 → ∀ ν : ℝ, 0 < ν →
        ∃ M : ABKModel d, M.nu = ν ∧ IsShellModel M γ cstar ∧ IsRotationInvariant M := by
  have hpsi := isShellProfile_radialProfile hd
  obtain ⟨a0, ha0, hS⟩ := shellLaw_gaussianShellLaw d hd _ hpsi
  have hg0 : 0 < gaussianCstar d a0 (radialProfile d) := gaussianCstar_pos hd hpsi ha0.ne'
  set g0 := gaussianCstar d a0 (radialProfile d)
  refine ⟨min g0 (3 / 2), lt_min hg0 (by norm_num), min_le_right _ _, ?_⟩
  intro cstar hc hc' γ hγ hγ' ν hν
  have hc'' : cstar ≤ g0 := hc'.trans (min_le_left _ _)
  have hratio : 0 < cstar / g0 := div_pos hc hg0
  set a := a0 * Real.sqrt (cstar / g0)
  have ha : 0 < a := mul_pos ha0 (Real.sqrt_pos.2 hratio)
  have ha' : a ≤ a0 := mul_le_of_le_one_right ha0.le
    (Real.sqrt_le_one.2 ((div_le_one hg0).2 hc''))
  have hca : gaussianCstar d a (radialProfile d) = cstar := by
    rw [gaussianCstar_mul, Real.sq_sqrt hratio.le, mul_div_cancel₀ cstar hg0.ne']
  have hP := hS a ha ha' γ hγ hγ'
  rw [hca] at hP
  obtain ⟨M, hν', hγM, hPM, hcM⟩ := exists_abkModel_of_shellLaw hP ν hν
  exact ⟨M, hν', ⟨hγM, hcM, pointRangeDependence_of_gaussian hpsi a γ M hPM⟩,
    isRotationInvariant_of_gaussian hpsi radialProfile_orthogonal a γ M hPM⟩

end IntermittentField.Provider.NonVacuity
