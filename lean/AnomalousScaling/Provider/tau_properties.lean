module

public import AnomalousScaling.Frozen.Defs.tau
import AnomalousScaling.Step.Tau.Basic

/-! # Proof of `AnomalousScaling.tau_properties`

AZ Lemma 3.6 (`l.tau`): `tau` and `molecularRatio` satisfy the defining equations of the variables
in `AnomalousScaling.Step.Tau.Basic`, where the four properties are proved. -/

public section

namespace AnomalousScaling.Provider

/-- AZ Lemma 3.6 (properties of `τ`). -/
theorem tau_properties (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℝ)
    (hγ : 0 < γ ∧ γ ≤ 1 / 256) (ν : ℝ) (hν : 0 < ν) :
    (∀ (l : ℤ) (g g' : ℕ), tau ν γ cstar l (g + g') = tau ν γ cstar l g + tau ν γ cstar (l + g) g') ∧
    (∀ (l : ℤ) (g : ℕ), Real.log 3 * γ * g / (1 + molecularRatio ν γ cstar l) ≤ tau ν γ cstar l g ∧
      tau ν γ cstar l g ≤ Real.log 3 * γ * g) ∧
    (∀ (l : ℤ) (g : ℕ), 0 ≤ Real.log 3 * γ * g - tau ν γ cstar l g ∧
      Real.log 3 * γ * g - tau ν γ cstar l g ≤ min (molecularRatio ν γ cstar l * (Real.log 3 * γ * g))
        (1 / 2 * Real.log (1 + molecularRatio ν γ cstar l))) ∧
    Antitone (molecularRatio ν γ cstar) :=
  -- the properties hold for every real `ν`
  have _ := hν
  have hϱ : ∀ l : ℤ, molecularRatio ν γ cstar l =
      ν ^ 2 * γ / (cstar * (3 : ℝ) ^ (2 * γ * (l : ℝ))) := fun _ ↦ rfl
  have hτ : ∀ (l : ℤ) (g : ℕ), tau ν γ cstar l g = 1 / 2 * Real.log
      ((molecularRatio ν γ cstar l + (3 : ℝ) ^ (2 * γ * (g : ℝ))) /
        (1 + molecularRatio ν γ cstar l)) := fun _ _ ↦ rfl
  ⟨Tau.tau_add hcstar.1 hγ.1 hϱ hτ, Tau.tau_bounds hcstar.1 hγ.1 hϱ hτ,
    Tau.tau_defect_bounds hcstar.1 hγ.1 hϱ hτ, Tau.varrho_antitone hcstar.1 hγ.1 hϱ⟩

end AnomalousScaling.Provider
