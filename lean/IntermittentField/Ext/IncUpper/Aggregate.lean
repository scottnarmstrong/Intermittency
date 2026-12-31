module

public import IntermittentField.Exponents.Oscillation.Sum.Pointwise
public import IntermittentField.Frozen.Defs.cellOf
public import AnomalousScaling.Frozen.Defs.cellAvg
import IntermittentField.Exponents.Oscillation.Sum.Count
import IntermittentField.Genealogy.Config.Cells
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Frozen.cellOf_eq_of_mem
import IntermittentField.Corollaries.LLN.Samp
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Aggregating the face moments

The round-to-cell map has fibers of volume (3^{nd}). The overlap estimate counts the fine cells of each
enlarged cube with their multiplicity. Normalization then gives an average on the scale (-1) cube.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- Integrating the local depth moments over the rounded centers is bounded by the global fine-cell moment. -/
theorem incUpper_lintegral_faceMoment {μ : Measure (Vec d)}
    (hμ : μ ≤ ENNReal.ofReal ((3 : ℝ) ^ (2 * d)) • volume)
    (u : Vec d → ℝ) (p : ℝ) {n : ℤ} (j₀ t : ℕ) (hn : n - t ≤ -1)
    (hcover : ∀ᵐ x ∂μ, cube (latticePt n (cellOf n x)) (n + j₀) ⊆ cube 0 (-1)) :
    (∫⁻ x, ENNReal.ofReal (exoscMoment u (latticePt n (cellOf n x)) (n + j₀) p (j₀ + t)) ∂μ) ≤
      ENNReal.ofReal ((3 : ℝ) ^ d * cellAvg (cellIndex d (n - t) (-1)) fun y ↦
        Book.Ch02.vecNorm (cubeFaceGrad (latticePt (n - t) y) (n - t) u) ^ p) := by
  classical
  let W := cube (0 : Vec d) (-1)
  let A (y : Fin d → ℤ) := exoscMoment u (latticePt n y) (n + j₀) p (j₀ + t)
  let F (a : Vec d) (k : ℤ) := Book.Ch02.vecNorm (cubeFaceGrad a k u) ^ p
  have hF (a : Vec d) (k : ℤ) : 0 ≤ F a k := Real.rpow_nonneg (Book.Ch02.vecNorm_nonneg _) _
  have hA (y : Fin d → ℤ) : 0 ≤ A y :=
    descendantsAverage_nonneg _ _ _ fun R _ ↦ hF _ _
  let ν := μ.map (cellOf n)
  let Z := (finite_cellIndex d n (-1)).toFinset.filter fun y ↦ cube (latticePt n y) (n + j₀) ⊆ W
  have hZ : ∀ᵐ y ∂ν, y ∈ (Z : Set (Fin d → ℤ)) := by
    refine (ae_map_iff (gnsplit_measurable_cellOf n).aemeasurable Z.measurableSet).2 ?_
    filter_upwards [hcover] with x hx
    refine Finset.mem_filter.2 ⟨(finite_cellIndex d n (-1)).mem_toFinset.2 ?_, hx⟩
    change latticePt n (cellOf n x) ∈ openCubeSet (originCube d (-1))
    rw [← cube_zero_eq]
    exact hx (mem_cube_iff_norm_sub_lt.2 (by rw [sub_self, norm_zero]; positivity))
  let w (y : Fin d → ℤ) := (ν {y}).toReal
  have hw (y : Fin d → ℤ) : ν {y} ≤ ENNReal.ofReal ((3 : ℝ) ^ (2 * d) * (3 ^ n) ^ d) := by
    rw [Measure.map_apply (gnsplit_measurable_cellOf n) (measurableSet_singleton y)]
    refine (hμ _).trans_eq ?_
    change ENNReal.ofReal ((3 : ℝ) ^ (2 * d)) * volume {x | cellOf n x = y} = _
    simp only [gnsplit_volume_cellOf,
      ENNReal.ofReal_mul (by positivity : 0 ≤ (3 : ℝ) ^ (2 * d)),
      ENNReal.ofReal_pow (by positivity : 0 ≤ (3 : ℝ) ^ n)]
  have hw' (y : Fin d → ℤ) : w y ≤ (3 : ℝ) ^ (2 * d) * 3 ^ (-(-n * d) : ℤ) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hw y)
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    simpa only [neg_mul, neg_neg, zpow_mul, zpow_natCast] using h
  have hsplit : (∫⁻ x, ENNReal.ofReal (A (cellOf n x)) ∂μ) =
      ENNReal.ofReal (∑ y ∈ Z, w y * A y) := by
    rw [← lintegral_map (Measurable.of_discrete : Measurable fun y ↦ ENNReal.ofReal (A y))
      (gnsplit_measurable_cellOf n)]
    change (∫⁻ y, ENNReal.ofReal (A y) ∂ν) = _
    have he : (fun y ↦ ENNReal.ofReal (A y)) =ᵐ[ν]
        (Z : Set (Fin d → ℤ)).indicator (fun y ↦ ENNReal.ofReal (A y)) :=
      hZ.mono fun y hy ↦ (Set.indicator_of_mem hy (fun y ↦ ENNReal.ofReal (A y))).symm
    rw [lintegral_congr_ae he, lintegral_indicator Z.measurableSet, lintegral_finset,
      ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hA y))]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hw y)), mul_comm]
  change (∫⁻ x, ENNReal.ofReal (A (cellOf n x)) ∂μ) ≤ _
  rw [hsplit]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum := exosc_cell_sum_le (J := -n) j₀ t W
    (TwoLevel.chainA_cube_subset _ (by norm_num)) Z w (C₀ := (3 : ℝ) ^ (2 * d))
    (by positivity) (fun y _ ↦ hw' y)
    (fun y hy ↦ by
      have h := (Finset.mem_filter.1 hy).2
      simpa only [neg_neg, show ((j₀ : ℤ) - -n) = n + j₀ by omega] using h)
    F hF
  simp only [neg_neg, show ((j₀ : ℤ) - -n) = n + j₀ by omega,
    show -(-n + (t : ℤ)) = n - t by omega, ← neg_mul] at hsum
  refine hsum.trans ?_
  let T := cellIndex d (n - t) (-1)
  let Y := {y ∈ cellIndex d (n - t) 0 | (cube (latticePt (n - t) y) (n - t) ∩ W).Nonempty}
  have hYT : Y ⊆ T := by
    intro y hy
    obtain ⟨x, hx, hxW⟩ := hy.2
    have he := cellOf_eq_of_mem hx
    rw [← he]
    exact gndesc_cellOf_mem hn hxW
  have hTf := finite_cellIndex d (n - t) (-1)
  have hYf := hTf.subset hYT
  have hncard : (hTf.toFinset.card : ℝ) = 3 ^ (d * (-1 - (n - t : ℤ)).toNat) := by
    rw [← Set.ncard_eq_toFinset_card _ hTf, TwoLevel.ncard_cellIndex_eq_pow hn]
    push_cast
    rfl
  change (3 : ℝ) ^ (2 * d) *
      (∑ᶠ y ∈ Y, (3 : ℝ) ^ ((n - t) * d : ℤ) * F (latticePt (n - t) y) (n - t)) ≤ _
  change _ ≤ (3 : ℝ) ^ d * cellAvg T (fun y ↦ F (latticePt (n - t) y) (n - t))
  rw [finsum_mem_eq_finite_toFinset_sum _ hYf,
    Corollaries.LLN.cellAvg_eq_sum hTf (fun y ↦ F (latticePt (n - t) y) (n - t)), hncard]
  calc
    _ ≤ (3 : ℝ) ^ (2 * d) *
        ∑ y ∈ hTf.toFinset, (3 : ℝ) ^ ((n - t) * d : ℤ) * F (latticePt (n - t) y) (n - t) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun y hy ↦ hTf.mem_toFinset.2 (hYT (hYf.mem_toFinset.1 hy)))
        (fun y _ _ ↦ mul_nonneg (zpow_nonneg (by norm_num) _) (hF _ _))
    _ = _ := by
      rw [← Finset.mul_sum]
      change (3 : ℝ) ^ (2 * d) * (3 ^ ((n - t) * d : ℤ) * ∑ y ∈ hTf.toFinset, F _ _) =
        (3 : ℝ) ^ d * ((∑ y ∈ hTf.toFinset, F _ _) / 3 ^ (d * (-1 - (n - t : ℤ)).toNat))
      have hcoeff : (3 : ℝ) ^ (2 * d) * 3 ^ ((n - t) * d : ℤ) =
          (3 : ℝ) ^ d * (3 ^ (d * (-1 - (n - t : ℤ)).toNat))⁻¹ := by
        rw [← zpow_natCast (3 : ℝ) (2 * d), ← zpow_natCast (3 : ℝ) d,
          ← zpow_natCast (3 : ℝ) (d * (-1 - (n - t : ℤ)).toNat), ← zpow_neg,
          ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
        congr 1
        push_cast [Int.toNat_of_nonneg (show 0 ≤ -1 - (n - t : ℤ) by omega)]
        ring
      rw [← mul_assoc, hcoeff, div_eq_mul_inv]
      ring

end IntermittentField
