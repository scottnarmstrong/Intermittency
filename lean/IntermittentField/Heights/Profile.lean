module

public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.profile
import IntermittentField.Frozen.height_eq_log_profile_div

/-! # Increments of `log S` and of the height

`sections/03-block.tex:7-8` (the increment bound `e.blk.step`, with `l' - l` scales in place of
one): `S_x = profile ν γ cstar x` satisfies `0 ≤ log S_y - log S_x ≤ γ (y - x) log 3` for `x ≤ y`,
hence `0 ≤ H_m(l) - H_m(l') ≤ γ (l' - l) log 3` for `l ≤ l' ≤ m - 2`. -/

public section

namespace IntermittentField

variable {ν γ cstar : ℝ}

theorem profile_pos (hγ : 0 < γ) (hc : 0 < cstar) (x : ℝ) : 0 < profile ν γ cstar x := by
  unfold profile
  have : 0 < cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * x) := by positivity
  exact Real.sqrt_pos.2 (by positivity)

theorem log_profile_sub_mem (hγ : 0 < γ) (hc : 0 < cstar) {x y : ℝ} (hxy : x ≤ y) :
    0 ≤ Real.log (profile ν γ cstar y) - Real.log (profile ν γ cstar x) ∧
      Real.log (profile ν γ cstar y) - Real.log (profile ν γ cstar x) ≤
        γ * (y - x) * Real.log 3 := by
  have hx := profile_pos (ν := ν) hγ hc x
  have hy := profile_pos (ν := ν) hγ hc y
  have hlog : Real.log (profile ν γ cstar y) - Real.log (profile ν γ cstar x) =
      Real.log (profile ν γ cstar y / profile ν γ cstar x) := (Real.log_div hy.ne' hx.ne').symm
  rw [hlog]
  have hA : 0 < cstar * γ⁻¹ := by positivity
  have hmul : (3 : ℝ) ^ (2 * γ * y) = (3 : ℝ) ^ (2 * γ * (y - x)) * (3 : ℝ) ^ (2 * γ * x) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have h1 : 1 ≤ (3 : ℝ) ^ (2 * γ * (y - x)) :=
    Real.one_le_rpow (by norm_num) (by have := sub_nonneg.2 hxy; positivity)
  have hx3 : 0 ≤ (3 : ℝ) ^ (2 * γ * x) := by positivity
  have hsq : profile ν γ cstar y ^ 2 ≤
      ((3 : ℝ) ^ (γ * (y - x)) * profile ν γ cstar x) ^ 2 := by
    have e : ((3 : ℝ) ^ (γ * (y - x))) ^ 2 = (3 : ℝ) ^ (2 * γ * (y - x)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
    rw [mul_pow, e, profile, profile, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      hmul]
    nlinarith [sq_nonneg ν, mul_nonneg hA.le hx3]
  have hle : profile ν γ cstar y ≤ (3 : ℝ) ^ (γ * (y - x)) * profile ν γ cstar x :=
    le_of_sq_le_sq hsq (by positivity)
  have hmono : profile ν γ cstar x ≤ profile ν γ cstar y := by
    apply Real.sqrt_le_sqrt
    have : (3 : ℝ) ^ (2 * γ * x) ≤ (3 : ℝ) ^ (2 * γ * y) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left this hA.le]
  refine ⟨Real.log_nonneg ((one_le_div hx).2 hmono), ?_⟩
  calc Real.log (profile ν γ cstar y / profile ν γ cstar x)
      ≤ Real.log ((3 : ℝ) ^ (γ * (y - x))) :=
        Real.log_le_log (by positivity) ((div_le_iff₀ hx).2 (by linarith))
    _ = γ * (y - x) * Real.log 3 := by rw [Real.log_rpow (by norm_num)]

/-- The height drops by at most `γ log 3` per scale, and never increases with the scale. -/
theorem height_sub_mem (hγ : 0 < γ) (hc : 0 < cstar) {m l l' : ℤ} (hll : l ≤ l')
    (hl' : l' ≤ m - 2) :
    0 ≤ height ν γ cstar m l - height ν γ cstar m l' ∧
      height ν γ cstar m l - height ν γ cstar m l' ≤ γ * ((l' : ℝ) - l) * Real.log 3 := by
  rw [height_eq_log_profile_div ν hγ hc (by omega), height_eq_log_profile_div ν hγ hc hl',
    Real.log_div (profile_pos hγ hc _).ne' (profile_pos hγ hc _).ne',
    Real.log_div (profile_pos hγ hc _).ne' (profile_pos hγ hc _).ne']
  have := log_profile_sub_mem (ν := ν) hγ hc (x := (l : ℝ) + 2) (y := (l' : ℝ) + 2)
    (by exact_mod_cast (by omega : l + 2 ≤ l' + 2))
  constructor <;> nlinarith [this.1, this.2]

end IntermittentField
