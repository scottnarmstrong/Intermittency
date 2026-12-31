module

public import IntermittentField.Frozen.exp_two_mul_height_and_bounds
public import IntermittentField.Frozen.height_zero
public import AnomalousScaling.Frozen.Defs.molecularRatio
import IntermittentField.Corollaries.LLN.Facts

/-! # Heights at small viscosity against the height at `ν = 0` (09:4)

If `ϱ_{n♭+2}(ν) ≤ ε` then `0 ≤ H⁰_m(l) − H^ν_m(l) ≤ ε / 2` for `n♭ ≤ l ≤ m − 2`: by (e.height.id),
`H^ν_m(l) ≥ t − ½ log (1 + ϱ_{l+2}(ν))`, `H⁰_m(l) = t`, and `ϱ_l` decreases in `l`.
-/

public section

open AnomalousScaling

namespace IntermittentField

/-- The height at viscosity `ν ≥ 0` is within `½ ϱ_{n♭+2}(ν)` below the height at `ν = 0`, for
`n♭ ≤ l ≤ m − 2`. -/
theorem zcomp_height_close {cstar γ : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) {ν : ℝ} (hν : 0 ≤ ν) {nb l m : ℤ} (hnb : nb ≤ l) (hlm : l ≤ m - 2) :
    0 ≤ height 0 γ cstar m l - height ν γ cstar m l ∧
      height 0 γ cstar m l - height ν γ cstar m l ≤
        molecularRatio ν γ cstar (nb + 2) / 2 := by
  obtain ⟨-, hlow, hup⟩ := exp_two_mul_height_and_bounds cstar hcstar γ hγ ν hν l m hlm
  rw [height_zero hlm]
  have hϱ : 0 ≤ molecularRatio ν γ cstar (l + 2) := by
    unfold molecularRatio
    have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (2 * γ * ((l + 2 : ℤ) : ℝ))
    have := hcstar.1
    have := hγ.1
    positivity
  have hmono := Corollaries.LLN.molecularRatio_anti (ν := ν) hγ.1 hcstar.1 (l := nb + 2) (l' := l + 2) (by omega)
  have hlog : Real.log (1 + molecularRatio ν γ cstar (l + 2)) ≤ molecularRatio ν γ cstar (l + 2) := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + molecularRatio ν γ cstar (l + 2))
    linarith
  have h1 := (le_max_right _ _).trans hlow
  constructor
  · linarith
  · linarith

end IntermittentField
