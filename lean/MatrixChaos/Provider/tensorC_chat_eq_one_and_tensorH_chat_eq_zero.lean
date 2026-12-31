module

public import MatrixChaos.Frozen.Defs.tensorC
public import MatrixChaos.Frozen.Defs.tensorH

/-! Proof of `MatrixChaos.tensorC_chat_eq_one_and_tensorH_chat_eq_zero`. -/

public section

namespace MatrixChaos.Provider

variable {d : ℕ}

theorem tensorC_chat_eq_one_and_tensorH_chat_eq_zero :
    tensorC (1 / 2) (1 / 2) = 1 ∧ tensorH (1 / 2) (1 / 2) = 0 := by
  norm_num [tensorC, tensorH]

end MatrixChaos.Provider
