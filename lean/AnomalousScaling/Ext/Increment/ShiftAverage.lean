module

public import AnomalousScaling.Ext.Increment.PointValues
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Dipole.Representer
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Shift averages over triadic cells

The affine map from the unit shift cube to a cell preserves normalized
volume. Summing over the triadic partition gives the spatial average in
AZ Lemma 14.14(a).
-/

public section

open MeasureTheory Homogenization
open scoped ENNReal Pointwise

namespace AnomalousScaling

variable {d : ℕ}

private theorem increment_volume_cube (y : Vec d) (n : ℤ) :
    volume (cube y n) = ENNReal.ofReal (((3 : ℝ) ^ n) ^ d) := by
  rw [← ENNReal.ofReal_toReal (volume_cube_lt_top y n).ne]
  congr 1
  change volume.real (cube y n) = _
  rw [cube, TwoLevel.azDipole_cube_eq_ball]
  exact TwoLevel.azDipole_volume_real_ball y (by positivity)

private theorem map_increment_shift (y : Vec d) (n : ℤ) :
    Measure.map (fun ϑ : cube (0 : Vec d) 0 ↦ y + (3 : ℝ) ^ n • ϑ.1) (shiftMeasure d) =
      (volume (cube y n))⁻¹ • volume.restrict (cube y n) := by
  let a : ℝ := (3 : ℝ) ^ n
  have ha : 0 < a := by dsimp [a]; positivity
  let T (x : Vec d) := y + a • x
  have hTm : Measurable T := (measurable_const_smul a).const_add y
  have hpre : T ⁻¹' cube y n = cube (0 : Vec d) 0 := by
    ext x
    simp only [Set.mem_preimage, cube, TwoLevel.azDipole_cube_eq_ball, zpow_zero, Metric.mem_ball,
      dist_eq_norm, sub_zero, T, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha.le]
    change a * ‖x‖ < a / 2 ↔ ‖x‖ < 1 / 2
    rw [show a / 2 = a * (1 / 2) by ring, mul_lt_mul_iff_right₀ ha]
  have hmap : Measure.map T volume = (volume (cube y n))⁻¹ • volume := by
    change Measure.map ((fun x : Vec d ↦ y + x) ∘ (a • ·)) volume = _
    rw [← Measure.map_map (measurable_const_add y) (measurable_const_smul a),
      Measure.map_addHaar_smul volume ha.ne', Measure.map_smul _ (measurable_const_add y).aemeasurable,
      (measurePreserving_add_left volume y).map_eq, increment_volume_cube,
      Module.finrank_fin_fun, abs_of_nonneg (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity : 0 < a ^ d)]
  change Measure.map (T ∘ Subtype.val) (Measure.comap Subtype.val volume) = _
  rw [← Measure.map_map hTm measurable_subtype_coe,
    map_comap_subtype_coe (measurableSet_cube _ _), ← hpre,
    ← Measure.restrict_map hTm (measurableSet_cube _ _), hmap, Measure.restrict_smul]

/-- The normalized average over a cell is its unit-shift integral. -/
private theorem increment_laverage_cell (y : Vec d) (n : ℤ) {f : Vec d → ℝ≥0∞}
    (hf : Measurable f) :
    (⨍⁻ x in cube y n, f x ∂volume) =
      ∫⁻ ϑ, f (y + (3 : ℝ) ^ n • ϑ.1) ∂shiftMeasure d := by
  have hT : Measurable (fun ϑ : cube (0 : Vec d) 0 ↦ y + (3 : ℝ) ^ n • ϑ.1) :=
    (measurable_const_smul ((3 : ℝ) ^ n) |>.const_add y).comp measurable_subtype_coe
  rw [← lintegral_map hf hT,
    map_increment_shift, setLAverage_eq']

/-- Averaging over a cube equals the normalized sum of its shifted cell integrals. -/
theorem increment_laverage_partition {n k : ℤ} (hk : n ≤ k) {f : Vec d → ℝ≥0∞}
    (hf : Measurable f) [Fintype (cellIndex d n k)] :
    (⨍⁻ x in cube (0 : Vec d) k, f x ∂volume) =
      (Fintype.card (cellIndex d n k) : ℝ≥0∞)⁻¹ *
        ∑ y : cellIndex d n k, ∫⁻ ϑ, f (latticePt n y.1 + (3 : ℝ) ^ n • ϑ.1) ∂shiftMeasure d := by
  obtain ⟨hdisj, -, hae⟩ := cube_cellPartition (d := d) hk (0 : Vec d)
  let C (y : cellIndex d n k) := cube (latticePt n y.1) n
  have hcover : cube (0 : Vec d) k =ᵐ[volume] ⋃ y, C y := by
    simpa only [zero_add, Set.biUnion_eq_iUnion, C, latticePt] using hae
  have hpair : Pairwise (fun i j ↦ Disjoint (C i) (C j)) := fun i j hij ↦ by
    simpa only [zero_add, C, latticePt] using hdisj i.2 j.2 (Subtype.val_injective.ne hij)
  have hmeas (y : cellIndex d n k) : MeasurableSet (C y) := measurableSet_cube _ _
  have hvol (y : cellIndex d n k) : volume (C y) = volume (cube (0 : Vec d) n) := by
    change volume (cube (latticePt n y.1) n) = _
    rw [increment_volume_cube, increment_volume_cube]
  have htot : volume (cube (0 : Vec d) k) =
      (Fintype.card (cellIndex d n k) : ℝ≥0∞) * volume (cube (0 : Vec d) n) := by
    rw [measure_congr hcover, measure_iUnion hpair hmeas, tsum_fintype]
    simp only [hvol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [setLAverage_eq', lintegral_smul_measure, setLIntegral_congr hcover,
    lintegral_iUnion hmeas hpair, tsum_fintype, smul_eq_mul]
  rw [htot, ENNReal.mul_inv, mul_assoc, Finset.mul_sum]
  · congr 1
    apply Finset.sum_congr rfl
    intro y _
    have h := increment_laverage_cell (latticePt n y.1) n hf
    rw [setLAverage_eq', lintegral_smul_measure, smul_eq_mul] at h
    change (volume (cube (0 : Vec d) n))⁻¹ * (∫⁻ x in C y, f x) = _
    rw [← hvol y]
    exact h
  · exact Or.inr (volume_cube_lt_top _ _).ne
  · exact Or.inr (volume_cube_pos _ _).ne'

end AnomalousScaling
