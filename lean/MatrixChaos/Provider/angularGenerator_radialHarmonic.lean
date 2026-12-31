module

public import MatrixChaos.Frozen.Defs.IsSphericalHarmonic
public import MatrixChaos.Frozen.Defs.angularGenerator
public import MatrixChaos.Frozen.Defs.angularEigenvalue
public import MatrixChaos.Frozen.Defs.radialHarmonic
import MatrixChaos.Angular.RadialHarmonic

/-! Proof of `MatrixChaos.angularGenerator_radialHarmonic`. -/

public section

namespace MatrixChaos.Provider

variable {d : ℕ}

/-- The algebraic eigenfunction identity in Proposition 2.10. -/
theorem angularGenerator_radialHarmonic (hd : 2 ≤ d) (p : ℝ) {j : ℕ} {h : (Fin d → ℝ) → ℝ}
    (hh : IsSphericalHarmonic j h) {y : Fin d → ℝ} (hy : y ≠ 0) :
    angularGenerator (radialHarmonic p h) y = angularEigenvalue d p j * radialHarmonic p h y := by
  obtain ⟨hLap, hRad⟩ := Angular.radialHarmonic_secondDerivatives p hh hy
  rw [angularGenerator, mul_assoc, hLap, hRad, angularEigenvalue]
  have hdim : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hminus : (d : ℝ) - 1 ≠ 0 := by linarith
  have hplus : (d : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hminus, hplus]
  ring

end MatrixChaos.Provider
