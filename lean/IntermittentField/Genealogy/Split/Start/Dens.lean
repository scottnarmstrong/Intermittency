module

public import AnomalousScaling.Frozen.Defs.cube
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import IntermittentField.Genealogy.Descent.Strip
import IntermittentField.Genealogy.Split.Basic

/-! # Densities of the translated starting point (Step 4 of Lemma 9.2, `06:84`)

The hypothesis `μ ≤ K 3^{-d s} Leb|_{□_s}` of `tendsto_cells_translated` is the form `μ ≤ (K/|□_s|) Leb|_{□_s}`
of `gndesc_strip`, `gndesc_lintegral_point`; and the law of `U + r` has the same bound if `U + r ∈ □_s` a.s. -/

public section

open MeasureTheory Homogenization AnomalousScaling

namespace IntermittentField

variable {d : ℕ}

/-- The density hypothesis of `tendsto_cells_translated` in the form of `gndesc_strip`. -/
theorem gnsplit_dens_of_frozen {μ : Measure (Vec d)} {K : ℝ} {s : ℤ}
    (h : μ ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * s))) • volume.restrict (cube (0 : Vec d) s)) :
    μ ≤ (ENNReal.ofReal K / volume (cube (0 : Vec d) s)) • volume.restrict (cube (0 : Vec d) s) := by
  convert h using 3
  have h3 : (0 : ℝ) < 3 ^ s := zpow_pos (by norm_num) _
  rw [gndesc_strip_volume_cube, ← ENNReal.ofReal_pow h3.le, ← ENNReal.ofReal_div_of_pos (pow_pos h3 d)]
  congr 1
  rw [← zpow_natCast, ← zpow_mul, zpow_neg, div_eq_mul_inv]
  congr 3
  ring

/-- The law of `u + r` has the density bound of `u`, if `u + r ∈ □_s` a.s. -/
theorem gnsplit_map_add_dens {μ : Measure (Vec d)} {c : ENNReal} {s : ℤ}
    (h : μ ≤ c • volume.restrict (cube (0 : Vec d) s)) (r : Vec d)
    (hr : ∀ᵐ u ∂μ, u + r ∈ cube (0 : Vec d) s) :
    μ.map (· + r) ≤ c • volume.restrict (cube (0 : Vec d) s) := by
  refine Measure.le_iff.2 fun A hA ↦ ?_
  rw [Measure.map_apply (measurable_add_const r) hA]
  have e : μ ((· + r) ⁻¹' A) = μ ((· + r) ⁻¹' (A ∩ cube (0 : Vec d) s)) :=
    measure_congr (by filter_upwards [hr] with u hu; simp [hu])
  rw [e]
  refine (h _).trans ?_
  simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' (gnsplit_measurableSet_cube (d := d) 0 s)]
  refine mul_le_mul' le_rfl ?_
  calc volume ((· + r) ⁻¹' (A ∩ cube (0 : Vec d) s) ∩ cube 0 s)
      ≤ volume ((· + r) ⁻¹' (A ∩ cube (0 : Vec d) s)) := measure_mono Set.inter_subset_left
    _ = volume (A ∩ cube (0 : Vec d) s) := measure_preimage_add_right _ _ _

end IntermittentField
