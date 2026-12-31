module

public import IntermittentField.Exponents.Oscillation.Sum.Pointwise
public import IntermittentField.Frozen.Defs.cellOf
public import AnomalousScaling.Frozen.Defs.cellAvg
import IntermittentField.Ext.IncUpper.Aggregate
import IntermittentField.Ext.IncUpper.Local
import IntermittentField.Genealogy.Config.Cells
import IntermittentField.Corollaries.Wedge.CellAvg
import AnomalousScaling.TwoLevel.WindowAB.CubicMaximum
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-!
# Spatial norms of rounded cell oscillations

Averaging the positive face moments and applying countable Minkowski yields
the spatial norm of the local oscillation series.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Algsuperdiff.Section4.Support
open scoped ENNReal

namespace IntermittentField

/-- The spatial (L^p) norm of the oscillation of a rounded cube, possibly
enlarged by three, is bounded by the series of global fine-cell moments. -/
theorem incUpper_eLpNorm_oscillation (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Vec d → ℝ), Continuous u →
      ∀ p : ℝ, 2 ≤ p → ∀ {μ : Measure (Vec d)}, μ ≤ ENNReal.ofReal ((3 : ℝ) ^ (2 * d)) • volume →
      ∀ (n : ℤ), n ≤ -1 → ∀ k : ℕ, k ≤ 1 →
      (∀ᵐ x ∂μ, cube (latticePt n (cellOf n x)) (n + k) ⊆ cube 0 (-1)) →
      eLpNorm (fun x ↦ ENNReal.ofReal (normalizedL2On (cube (latticePt n (cellOf n x)) (n + k))
        (fun y ↦ u y - volumeAverage (cube (latticePt n (cellOf n x)) (n + k)) u)))
        (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (C * (3 : ℝ) ^ (n + k)) * ∑' j : ℕ,
        ENNReal.ofReal ((3 : ℝ) ^ (-(j : ℤ)) *
          (cellAvg (cellIndex d (n - j) (-1)) fun y ↦
            Book.Ch02.vecNorm (cubeFaceGrad (latticePt (n - j) y) (n - j) u) ^ p) ^ (1 / p)) := by
  obtain ⟨C, hC, hloc⟩ := incUpper_oscillation_le_faceMoment d
  refine ⟨C * (3 : ℝ) ^ d, by positivity, fun u hu p hp μ hμ n hn k hk hcover ↦ ?_⟩
  let A (j : ℕ) (x : Vec d) := exoscMoment u (latticePt n (cellOf n x)) (n + k) p (k + j)
  let M (j : ℕ) := cellAvg (cellIndex d (n - j) (-1)) fun y ↦
    Book.Ch02.vecNorm (cubeFaceGrad (latticePt (n - j) y) (n - j) u) ^ p
  let w (j : ℕ) := (3 : ℝ) ^ (-(j : ℤ))
  let F (j : ℕ) (x : Vec d) := ENNReal.ofReal (w j * A j x ^ (1 / p))
  let O (x : Vec d) := ENNReal.ofReal (normalizedL2On (cube (latticePt n (cellOf n x)) (n + k))
    (fun y ↦ u y - volumeAverage (cube (latticePt n (cellOf n x)) (n + k)) u))
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  have hpinv : 0 ≤ 1 / p := by positivity
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_two.trans hp)
  have hA (j : ℕ) (x : Vec d) : 0 ≤ A j x :=
    descendantsAverage_nonneg _ _ _ fun R _ ↦ Real.rpow_nonneg (Book.Ch02.vecNorm_nonneg _) _
  have hM (j : ℕ) : 0 ≤ M j :=
    Corollaries.Wedge.wedge_cellAvg_nonneg (fun _ ↦ Real.rpow_nonneg (Book.Ch02.vecNorm_nonneg _) _)
  have hw (j : ℕ) : 0 ≤ w j := zpow_nonneg (by norm_num) _
  have hmA (j : ℕ) : Measurable (A j) :=
    (Measurable.of_discrete : Measurable (fun y : Fin d → ℤ ↦
      exoscMoment u (latticePt n y) (n + k) p (k + j))).comp (gnsplit_measurable_cellOf n)
  have hmF (j : ℕ) : Measurable (F j) := (measurable_const.mul ((hmA j).pow_const (1 / p))).ennreal_ofReal
  have hmO : Measurable O :=
    (Measurable.of_discrete : Measurable (fun y : Fin d → ℤ ↦ ENNReal.ofReal
      (normalizedL2On (cube (latticePt n y) (n + k))
        (fun x ↦ u x - volumeAverage (cube (latticePt n y) (n + k)) u)))).comp (gnsplit_measurable_cellOf n)
  have hterm (j : ℕ) :
      eLpNorm (F j) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal ((3 : ℝ) ^ d) *
        ENNReal.ofReal (w j * M j ^ (1 / p)) := by
    have hpow (x : Vec d) : F j x ^ p = ENNReal.ofReal (w j ^ p) * ENNReal.ofReal (A j x) := by
      dsimp only [F]
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hw j) (Real.rpow_nonneg (hA j x) _)) hp0.le,
        Real.mul_rpow (hw j) (Real.rpow_nonneg (hA j x) _),
        ← Real.rpow_mul (hA j x), one_div_mul_cancel hp0.ne', Real.rpow_one,
        ENNReal.ofReal_mul (Real.rpow_nonneg (hw j) _)]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top (hmF j).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    simp_rw [enorm_eq_self, hpow]
    rw [lintegral_const_mul _ (hmA j).ennreal_ofReal, ENNReal.mul_rpow_of_nonneg _ _ hpinv,
      ← ENNReal.ofReal_rpow_of_nonneg (hw j) hp0.le, ← ENNReal.rpow_mul,
      mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    have hbound := ENNReal.rpow_le_rpow
      (incUpper_lintegral_faceMoment hμ u p k j (by omega) hcover) hpinv
    change (∫⁻ x, ENNReal.ofReal (A j x) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal ((3 : ℝ) ^ d * M j) ^ (1 / p) at hbound
    have hfac : ENNReal.ofReal ((3 : ℝ) ^ d) ^ (1 / p) ≤ ENNReal.ofReal ((3 : ℝ) ^ d) := by
      have hbase : 1 ≤ ENNReal.ofReal ((3 : ℝ) ^ d) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by norm_num))
      calc
        _ ≤ ENNReal.ofReal ((3 : ℝ) ^ d) ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le hbase ((div_le_iff₀ hp0).2 (by linarith))
        _ = _ := ENNReal.rpow_one _
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hpinv,
      ENNReal.ofReal_rpow_of_nonneg (hM j) hpinv] at hbound
    rw [ENNReal.ofReal_mul (hw j)]
    calc
      _ ≤ ENNReal.ofReal (w j) * (ENNReal.ofReal ((3 : ℝ) ^ d) * ENNReal.ofReal (M j ^ (1 / p))) :=
        mul_le_mul' le_rfl (hbound.trans (mul_le_mul' hfac le_rfl))
      _ = _ := by ac_rfl
  change eLpNorm O (ENNReal.ofReal p) μ ≤
    ENNReal.ofReal ((C * (3 : ℝ) ^ d) * 3 ^ (n + k)) * ∑' j : ℕ, ENNReal.ofReal (w j * M j ^ (1 / p))
  have hO : ∀ᵐ x ∂μ, ‖O x‖ₑ ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (n + k)) *
      ‖(∑' j : ℕ, F j x)‖ₑ := Filter.Eventually.of_forall fun x ↦ by
    simp only [enorm_eq_self]
    exact hloc u hu (latticePt n (cellOf n x)) _ p hp k hk
  calc
    _ ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (n + k)) *
        eLpNorm (fun x ↦ ∑' j, F j x) (ENNReal.ofReal p) μ :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ hmO.aestronglyMeasurable hO
    _ ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (n + k)) *
        ∑' j : ℕ, ENNReal.ofReal ((3 : ℝ) ^ d) * ENNReal.ofReal (w j * M j ^ (1 / p)) :=
      mul_le_mul' le_rfl ((TwoLevel.windowAB_eLpNorm_tsum_le hmF hp1 ENNReal.ofReal_ne_top).trans
        (ENNReal.tsum_le_tsum hterm))
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring

end IntermittentField
