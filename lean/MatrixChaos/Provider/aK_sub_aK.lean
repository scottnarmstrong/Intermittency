module

public import MatrixChaos.Frozen.Defs.aK

/-! Proof of `MatrixChaos.aK_sub_aK`. -/

public section

namespace MatrixChaos.Provider

variable {d : ℕ}

theorem aK_sub_aK (_hd : 2 ≤ d) {k : ℕ} (hk : 1 ≤ k) (_hkd : k ≤ d) :
    aK d k - aK d (k - 1) =
      d * ((d : ℝ) - 2 * k + 1) / (2 * ((d : ℝ) - 1) * ((d : ℝ) + 2)) := by
  simp only [aK, Nat.cast_sub hk, Nat.cast_one]
  ring

end MatrixChaos.Provider
