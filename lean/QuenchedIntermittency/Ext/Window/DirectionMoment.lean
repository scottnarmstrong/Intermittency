module

public import IntermittentField.Frozen.Defs.structureFn
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
import IntermittentField.Crossover.Columns.Moments

/-! # Comparing directional structure moments on the pressure range -/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- Two unit directions have structure moments within a factor `d^p` for `p ≥ 1`. -/
theorem qwindow_structureFn_direction_le_of_one_le {d : ℕ} (hd : 2 ≤ d) {cstar γ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hrot : IsRotationInvariant M) {p : ℝ} (hp : 1 ≤ p) {n m : ℤ} (hm : n + 2 ≤ m)
    {e u : Vec d} (he : vecNorm e = 1) (hu : vecNorm u = 1) :
    haveI := neZero_of_model M
    structureFn M u p m n hm ≤ ENNReal.ofReal ((d : ℝ) ^ p) * structureFn M e p m n hm := by
  let : NeZero d := neZero_of_model M
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hdpos : 0 < (d : ℝ) := zero_lt_one.trans_le hd1
  by_cases hp₂ : 2 ≤ p
  · have he' := columns_signedPerm_moment_bounds hd hcstar M hM hrot hm hp₂ e he
    have hu' := columns_signedPerm_moment_bounds hd hcstar M hM hrot hm hp₂ u hu
    have hcancel : ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * ENNReal.ofReal ((d : ℝ) ^ (-p / 2)) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hdpos,
        show p / 2 + -p / 2 = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
    have h := mul_le_mul' (le_refl (ENNReal.ofReal ((d : ℝ) ^ (p / 2)))) he'.2.2.1
    rw [← mul_assoc, hcancel, one_mul] at h
    exact hu'.2.2.2.trans (h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le hd1 (by linarith))) le_rfl))
  · have he' := columns_signedPerm_moment_bounds_le_two hd hcstar M hM hrot hm hp (le_of_not_ge hp₂) e he
    have hu' := columns_signedPerm_moment_bounds_le_two hd hcstar M hM hrot hm hp (le_of_not_ge hp₂) u hu
    have hcancel : ENNReal.ofReal (d : ℝ) * ENNReal.ofReal (d : ℝ)⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul hdpos.le, mul_inv_cancel₀ hdpos.ne', ENNReal.ofReal_one]
    have h := mul_le_mul' (le_refl (ENNReal.ofReal (d : ℝ))) he'.2.2.1
    rw [← mul_assoc, hcancel, one_mul] at h
    exact hu'.2.2.2.trans (h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      ((Real.rpow_one (d : ℝ)).ge.trans (Real.rpow_le_rpow_of_exponent_le hd1 hp))) le_rfl))

end QuenchedIntermittency
