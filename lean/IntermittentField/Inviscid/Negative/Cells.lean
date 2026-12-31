module

public import IntermittentField.Inviscid.Coarse.Geometry
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Genealogy.Config.Cells
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Genealogy.Descent.Strip

/-!
# Cell averages over `𝒞_n(D)` as a kernel operator (Step 1 of the proof of Theorem 3.1(c))

`sections/07-inviscid.tex:159-162`. For `n ≤ 0` the cell of `x ∈ D = □_0` is
`D ∩ {y | cellOf n y = cellOf n x}`; it has volume `3^{nd}` and agrees almost everywhere with the
cube `3^n z + □_n` of `ivcoarse_projection`. The operator `P_n`, acting on complex functions, is the
average over the cell of `x`; it is self-adjoint on `L²(D)` and `P_{n-1} P_n = P_n`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal Pointwise

namespace IntermittentField

variable {d : ℕ}

/-- The cell of `x` in `𝒞_n(D)`, as a subset of `D`. -/
@[expose] def ivneg_cell (n : ℤ) (x : Vec d) : Set (Vec d) :=
  cube 0 0 ∩ {y | cellOf n y = cellOf n x}

/-- `P_n g (x)`: the average of `g` over the cell of `x` in `𝒞_n(D)`. -/
@[expose] noncomputable def ivneg_avg (n : ℤ) (g : Vec d → ℂ) (x : Vec d) : ℂ :=
  (((3 : ℝ) ^ n) ^ d)⁻¹ • ∫ y in ivneg_cell n x, g y

theorem ivneg_measurableSet_cube : MeasurableSet (cube (0 : Vec d) 0) := measurableSet_cube 0 0

theorem ivneg_measurableSet_cell (n : ℤ) (x : Vec d) : MeasurableSet (ivneg_cell n x) :=
  (measurableSet_cube 0 0).inter
    ((gnsplit_measurable_cellOf n) (measurableSet_singleton _))

theorem ivneg_cube_volume (c : Vec d) (n : ℤ) :
    volume (cube c n) = ENNReal.ofReal ((3 : ℝ) ^ n) ^ d := by
  rw [show cube c n = c +ᵥ cube (0 : Vec d) n by unfold cube; rw [vadd_vadd, add_zero], measure_vadd,
    gndesc_strip_volume_cube]

/-- The cube of the cell of `x ∈ D` is contained in the cell. -/
theorem ivneg_cube_subset_cell {n : ℤ} (hn : n ≤ 0) {x : Vec d} (hx : x ∈ cube (0 : Vec d) 0) :
    cube (ivcoarse_centre n (cellOf n x)) n ⊆ ivneg_cell n x := fun _ hy ↦
  ⟨ivcoarse_cube_subset hn (gndesc_cellOf_mem hn hx) hy, cellOf_eq_of_mem hy⟩

/-- The cell of `x ∈ D` has volume `3^{nd}`. -/
theorem ivneg_volume_cell {n : ℤ} (hn : n ≤ 0) {x : Vec d} (hx : x ∈ cube (0 : Vec d) 0) :
    volume (ivneg_cell n x) = ENNReal.ofReal ((3 : ℝ) ^ n) ^ d := by
  refine le_antisymm ?_ ?_
  · rw [← gnsplit_volume_cellOf n (cellOf n x)]
    exact measure_mono Set.inter_subset_right
  · rw [← ivneg_cube_volume (ivcoarse_centre n (cellOf n x)) n]
    exact measure_mono (ivneg_cube_subset_cell hn hx)

/-- The cell of `x ∈ D` agrees almost everywhere with the cube of `ivcoarse_projection`. -/
theorem ivneg_cell_ae_eq {n : ℤ} (hn : n ≤ 0) {x : Vec d} (hx : x ∈ cube (0 : Vec d) 0) :
    cube (ivcoarse_centre n (cellOf n x)) n =ᵐ[volume] ivneg_cell n x := by
  refine ae_eq_of_subset_of_measure_ge (ivneg_cube_subset_cell hn hx) ?_
    (cube_isDomain _ n).1.measurableSet.nullMeasurableSet (by
      rw [ivneg_volume_cell hn hx]; finiteness)
  rw [ivneg_volume_cell hn hx, ivneg_cube_volume]

/-- `P_n g` is `ivcoarse_projection` on real functions. -/
theorem ivneg_avg_ofReal {n : ℤ} (hn : n ≤ 0) (f : Vec d → ℝ) {x : Vec d}
    (hx : x ∈ cube (0 : Vec d) 0) :
    ivneg_avg n (fun y ↦ (f y : ℂ)) x =
      (volumeAverage (cube (ivcoarse_centre n (cellOf n x)) n) f : ℂ) := by
  have h1 := setIntegral_congr_set (ivneg_cell_ae_eq hn hx) (f := f)
  have h2 : (volume (cube (ivcoarse_centre n (cellOf n x)) n)).toReal = ((3 : ℝ) ^ n) ^ d := by
    rw [ivneg_cube_volume, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  simp only [ivneg_avg, volumeAverage, h2]
  rw [h1, integral_complex_ofReal (μ := volume.restrict (ivneg_cell n x)), Complex.real_smul]
  push_cast
  rfl

end IntermittentField
