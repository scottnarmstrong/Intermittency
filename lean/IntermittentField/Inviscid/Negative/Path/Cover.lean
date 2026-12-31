module

public import IntermittentField.Inviscid.Negative.Cells
public import IntermittentField.Inviscid.Coarse.Geometry
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
public import AnomalousScaling.Prelim.HomogDet.Besov

/-!
# The cells of `𝒞_n(D)` cover `D` almost everywhere

`sections/07-inviscid.tex:132,160`. For `n ≤ 0` the finitely many cubes `3^n z + □_n`,
`z ∈ cellIndex d n 0`, are disjoint and have total volume `1 = |D|`, so they cover `D` up to a null
set; the sum over cells of (e.inv.coarse) is an integral over `D`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The cubes of the cells of `𝒞_n(D)` cover `D` almost everywhere (`n ≤ 0`): integrals over `D`
are integrals over their union, indexed by the finite set `cellIndex d n 0`. -/
theorem ivneg_setLIntegral_cells {n : ℤ} (hn : n ≤ 0) (g : Vec d → ℝ≥0∞) :
    ∫⁻ x in cube (0 : Vec d) 0, g x =
      ∫⁻ x in ⋃ z ∈ (finite_cellIndex_of_le (d := d) hn).toFinset, cube (ivcoarse_centre n z) n, g x := by
  set T := (finite_cellIndex_of_le (d := d) hn).toFinset with hT
  set W := ⋃ z ∈ T, cube (ivcoarse_centre n z) n with hW
  have hmeas : ∀ z ∈ T, MeasurableSet (cube (ivcoarse_centre n z) n) := fun z _ ↦
    (cube_isDomain _ n).1.measurableSet
  have hdisj : (T : Set (Fin d → ℤ)).PairwiseDisjoint fun z ↦ cube (ivcoarse_centre n z) n :=
    fun z _ z' _ h ↦ ivcoarse_cube_disjoint n h
  have hsub : W ⊆ cube (0 : Vec d) 0 := Set.iUnion₂_subset fun z hz ↦
    ivcoarse_cube_subset hn ((Set.Finite.mem_toFinset _).1 hz)
  have hvol : volume W = volume (cube (0 : Vec d) 0) := by
    rw [hW, measure_biUnion_finset hdisj hmeas, Finset.sum_congr rfl fun z _ ↦ ivneg_cube_volume _ n,
      Finset.sum_const, hT, ← Set.ncard_eq_toFinset_card _ (finite_cellIndex_of_le (d := d) hn),
      TwoLevel.ncard_cellIndex_eq_pow hn, ivneg_cube_volume, nsmul_eq_mul]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
    have h1 : (0 - -(m : ℤ)).toNat = m := by simp
    rw [h1, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow
      (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, zpow_zero, one_pow]
    rw [mul_comm m d]
    exact mul_inv_cancel₀ (pow_ne_zero (d * m) (by norm_num : (3 : ℝ) ≠ 0))
  have hae : W =ᵐ[volume] cube (0 : Vec d) 0 :=
    ae_eq_of_subset_of_measure_ge hsub hvol.ge (Finset.measurableSet_biUnion T hmeas).nullMeasurableSet
      (by rw [ivneg_cube_volume]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  exact (setLIntegral_congr hae.symm)

end IntermittentField
