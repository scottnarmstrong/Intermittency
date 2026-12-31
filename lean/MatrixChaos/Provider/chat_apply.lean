module

public import MatrixChaos.Frozen.Defs.chat

/-! Proof of `MatrixChaos.chat_apply`. -/

public section

namespace MatrixChaos.Provider

variable {d : ℕ}

theorem chat_apply (hd : 2 ≤ d) (i j k l : Fin d) :
    chat d i j k l =
      (((d : ℝ) + 1) * (if i = k then 1 else 0) * (if j = l then 1 else 0)
        - (if i = l then 1 else 0) * (if j = k then 1 else 0)
        - (if i = j then 1 else 0) * (if k = l then 1 else 0)) / (((d : ℝ) - 1) * (d + 2)) := by
  have h0 : (d : ℝ) ≠ 0 := by positivity
  have h1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact sub_ne_zero.2 (by linarith)
  have h2 : (d : ℝ) + 2 ≠ 0 := by positivity
  simp only [chat, isoTensor, lambdaS, lambdaOmega]
  field_simp
  ring

end MatrixChaos.Provider
