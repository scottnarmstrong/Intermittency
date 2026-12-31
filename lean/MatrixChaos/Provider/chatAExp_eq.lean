module

public import MatrixChaos.Frozen.Defs.chatAExp

/-! Proof of `MatrixChaos.chatAExp_eq`. -/

public section

namespace MatrixChaos.Provider

variable {d : ℕ}

theorem chatAExp_eq (hd : 2 ≤ d) (p : ℝ) :
    chatAExp d p = p * (p + d) / (2 * ((d : ℝ) + 2)) := by
  have h2 : (d : ℝ) + 2 ≠ 0 := by positivity
  simp only [chatAExp, tensorAExp, tensorA, tensorC, tensorB]
  field_simp
  ring

end MatrixChaos.Provider
