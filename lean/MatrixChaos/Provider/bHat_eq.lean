module

public import MatrixChaos.Frozen.Defs.bHat

/-! Proof of `MatrixChaos.bHat_eq`. -/

public section

namespace MatrixChaos.Provider

variable {d : ℕ}

theorem bHat_eq (_hd : 2 ≤ d) : bHat d = 1 / ((d : ℝ) + 2) := by
  simp only [bHat, tensorB]
  ring

end MatrixChaos.Provider
