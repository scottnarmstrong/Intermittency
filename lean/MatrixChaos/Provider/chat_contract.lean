module

public import MatrixChaos.Frozen.Defs.chat
import MatrixChaos.Tensor.Algebra.Contract

/-! Proof of `MatrixChaos.chat_contract`. -/

public section

namespace MatrixChaos.Provider

variable {d : ℕ}

theorem chat_contract (hd : 2 ≤ d) :
    (∀ k l : Fin d, ∑ i, chat d i i k l = 0) ∧ (∀ i l : Fin d, ∑ j, chat d i j j l = 0) ∧
    (∀ j l : Fin d, ∑ i, chat d i j i l = if j = l then 1 else 0) ∧
    (∀ i k : Fin d, ∑ j, chat d i j k j = if i = k then 1 else 0) := by
  have hc : tensorC (1 / 2) (1 / 2) = 1 := by norm_num [tensorC]
  have hh : tensorH (1 / 2) (1 / 2) = 0 := by norm_num [tensorH]
  refine ⟨Tensor.sum_isoTensor_iikl hd _ _, fun i l => ?_, fun j l => ?_, fun i k => ?_⟩
  · simp only [chat, Tensor.sum_isoTensor_ijjl hd, hh, zero_mul]
  · simp only [chat, Tensor.sum_isoTensor_ijil hd, hc, one_mul]
  · simp only [chat, Tensor.sum_isoTensor_ijkj hd, hc, one_mul]

end MatrixChaos.Provider
