module

public import LagrangianIntermittency.Floor.Face.Cell

/-! # The deterministic bound `|𝔹_Q ξ| ≤ d 3^{m-n}` for a unit slope (§9, Step 3)

`sections/06-floor.tex:36`, used in `paper6/paper/source/sections/12-paths.tex:38` for the
exceptional-event term: for a unit vector `ξ`, `n ≤ m − 2` and every cell `Q` of `𝒞_n(□_{m-2})`,
`|𝔹_Q ξ| ≤ d 3^{m-n}` for every sample at the viscosity `M.nu > 0`. It is
`liface_cellGradient_le` (`3^{-(m-n)}|𝔹_Q ξ| ≤ d|ξ|`) at `|ξ| = 1`. -/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace LagrangianIntermittency.Ext.Path

variable {d : ℕ}

/-- **Step 3 of the proof of `g_{m,n}(ξ) ≤ d`**: `|𝔹_Q ξ| ≤ d 3^{m-n}` for a unit vector `ξ`, every
cell `Q = latticePt n z + □_n` of `𝒞_n(□_{m-2})`, every sample, at every viscosity `ν = M.nu > 0`. -/
theorem cellMatrix_apply_le (M : ABKModel d) {m n : ℤ} (hnm : n + 2 ≤ m) {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d n (m - 2)) (ω : ℤ → ShellField d) {ξ : Vec d} (hξ : vecNorm ξ = 1) :
    haveI := neZero_of_model M
    vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ≤
      d * (3 : ℝ) ^ (m - n) := by
  have := neZero_of_model M
  have h := liface_cellGradient_le M hnm hz ω ξ
  rw [hξ, mul_one, zpow_neg, ← div_eq_inv_mul, div_le_iff₀ (zpow_pos (by norm_num) _)] at h
  exact h

end LagrangianIntermittency.Ext.Path
