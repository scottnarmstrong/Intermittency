module

public import MatrixChaos.Frozen.Defs.aHat

/-! Proof of `MatrixChaos.aHat_eq`. -/

public section

namespace MatrixChaos.Provider

variable {d : ℕ}

theorem aHat_eq (hd : 2 ≤ d) : aHat d = d / (2 * ((d : ℝ) + 2)) := by
  have h2 : (d : ℝ) + 2 ≠ 0 := by positivity
  simp only [aHat, tensorA, tensorC, tensorB]
  field_simp
  ring

end MatrixChaos.Provider
