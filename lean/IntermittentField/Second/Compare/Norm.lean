module

public import IntermittentField.Second.Frac.Energy
public import AnomalousScaling.Prelim.Compare.Comparison

/-!
# Averages over the unit cube

The unit cube `D` has volume `1`: its averages are integrals, and the `L²(D)` norm of an `H¹(D)`
function is `normalizedL2On`.
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Section4.Support

variable {d : ℕ}

/-- Averages over the unit cube `D` are integrals. -/
theorem socomp_volumeAverage_cube (f : Vec d → ℝ) :
    volumeAverage (cube (0 : Vec d) 0) f = ∫ x in cube (0 : Vec d) 0, f x := by
  rw [volumeAverage, sofrac_volume_cube, ENNReal.toReal_one, inv_one, one_mul]

/-- The `L²(D)` norm of the class of an `H¹(D)` function is `normalizedL2On`. -/
theorem socomp_norm_toScalarL2 (z : H1Function (cube (0 : Vec d) 0)) :
    ‖z.toScalarL2‖ = normalizedL2On (cube (0 : Vec d) 0) z.toFun := by
  rw [normalizedL2On, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def,
    socomp_volumeAverage_cube]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [z.coeFn_toScalarL2] with x hx
  rw [hx]
  simp [sq]

end IntermittentField
