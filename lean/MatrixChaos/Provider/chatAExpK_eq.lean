module

public import MatrixChaos.Frozen.Defs.chatAExp
public import MatrixChaos.Frozen.Defs.chatAExpK

/-! Proof of `MatrixChaos.chatAExpK_eq`. -/

public section

namespace MatrixChaos.Provider

variable {d : ℕ}

theorem chatAExpK_eq (hd : 2 ≤ d) {k : ℕ} (_hk : k ≤ d) (p : ℝ) :
    chatAExpK d k p = k * ((d : ℝ) - k) / ((d : ℝ) - 1) * chatAExp d p := by
  have h1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact sub_ne_zero.2 (by linarith)
  have h2 : (d : ℝ) + 2 ≠ 0 := by positivity
  simp only [chatAExpK, aK, bK, chatAExp, tensorAExp, tensorA, tensorC, tensorB]
  field_simp
  ring

end MatrixChaos.Provider
