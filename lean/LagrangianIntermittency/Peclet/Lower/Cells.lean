module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Model.CellPartition.Basic
public import AnomalousScaling.Prelim.HomogDet.Besov

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # Jensen on the cells of `□_k` (`sections/05:70-71`)

For a vector field `F ∈ L²(□_k)` and `n ≤ k`, the average over the cells `y + □_n` of `|(F)_{cell}|^p`
is at most the average of `|F|^p` over `□_k` (`lipec_cells_le`), the cells partitioning `□_k` up to a null
set (AZ's `volumeAverage_cube_eq_cellAvg`). -/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace LagrangianIntermittency.Peclet

variable {d : ℕ}

/-- The Euclidean norm of an average is at most the average of the norms. -/
theorem lipec_vecNorm_average_le {U : Set (Vec d)} (hU : 0 < (volume U).toReal) {F : Vec d → Vec d}
    (hF : IntegrableOn F U) :
    Book.Ch02.vecNorm (volumeAverageVec U F) ≤ volumeAverage U fun x ↦ Book.Ch02.vecNorm (F x) := by
  have hG : Integrable (fun y ↦ (WithLp.toLp 2 (F y) : EuclideanSpace ℝ (Fin d))) (volume.restrict U) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).symm.integrable_comp_iff.2 hF
  have h : (WithLp.toLp 2 (volumeAverageVec U F) : EuclideanSpace ℝ (Fin d)) =
      (volume U).toReal⁻¹ • ∫ y in U, (WithLp.toLp 2 (F y) : EuclideanSpace ℝ (Fin d)) := by
    ext i
    have : ∫ x in U, F x i = (∫ y in U, (WithLp.toLp 2 (F y) : EuclideanSpace ℝ (Fin d))).ofLp i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hG
    simp [volumeAverageVec, volumeAverage, this]
  change ‖(WithLp.toLp 2 (volumeAverageVec U F) : EuclideanSpace ℝ (Fin d))‖ ≤ _
  rw [h, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hU.le), volumeAverage]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.2 hU.le)

/-- Jensen on one set `U` of positive finite measure. -/
theorem lipec_average_pow_le {U : Set (Vec d)} (h0 : volume U ≠ 0) (h1 : volume U ≠ ⊤)
    {F : Vec d → Vec d} (hF : IntegrableOn F U) {p : ℝ} (hp : 1 ≤ p)
    (hFp : IntegrableOn (fun x ↦ Book.Ch02.vecNorm (F x) ^ p) U) :
    Book.Ch02.vecNorm (volumeAverageVec U F) ^ p ≤
      volumeAverage U fun x ↦ Book.Ch02.vecNorm (F x) ^ p := by
  have hU : 0 < (volume U).toReal := ENNReal.toReal_pos h0 h1
  have hn : IntegrableOn (fun x ↦ Book.Ch02.vecNorm (F x)) U := by
    have : IntegrableOn (fun x ↦ ‖(WithLp.toLp 2 (F x) : EuclideanSpace ℝ (Fin d))‖) U :=
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).symm.integrable_comp_iff.2 hF).norm
    exact this
  have hJ := (convexOn_rpow hp).map_set_average_le (continuousOn_id.rpow_const fun _ _ ↦ Or.inr
    (by linarith)) isClosed_Ici h0 h1 (Filter.Eventually.of_forall fun x ↦
      Set.mem_Ici.2 (by exact norm_nonneg _)) hn hFp
  simp only [setAverage_eq, smul_eq_mul, measureReal_def] at hJ
  exact (Real.rpow_le_rpow (norm_nonneg _) (lipec_vecNorm_average_le hU hF) (by linarith)).trans hJ

private theorem lipec_volume_cube (x : Vec d) (n : ℤ) [NeZero d] :
    volume (cube x n) ≠ 0 ∧ volume (cube x n) ≠ ⊤ :=
  ⟨((cube_isDomain x n).1.measure_pos volume (cube_isDomain x n).2.2).ne',
    (cube_isDomain x n).2.1.measure_lt_top.ne⟩

/-- **Jensen on the cells** (`sections/05:70`): the average over the cells of `n ≤ k` of
`|(F)_cell|^p` is at most `⨍_{□_k} |F|^p`, as an inequality in `[0, ∞]`. -/
theorem lipec_cells_le [NeZero d] {n k : ℤ} (hk : n ≤ k) {F : Vec d → Vec d}
    (hF : IntegrableOn F (cube 0 k)) {p : ℝ} (hp : 1 ≤ p) :
    ENNReal.ofReal (cellAvg (cellIndex d n k) fun y ↦
        Book.Ch02.vecNorm (volumeAverageVec (cube (latticePt n y.1) n) F) ^ p) ≤
      (volume (cube (0 : Vec d) k))⁻¹ *
        ∫⁻ x in cube 0 k, ENNReal.ofReal (Book.Ch02.vecNorm (F x) ^ p) := by
  obtain ⟨hV0, hV1⟩ := lipec_volume_cube (0 : Vec d) k
  by_cases hI : ∫⁻ x in cube 0 k, ENNReal.ofReal (Book.Ch02.vecNorm (F x) ^ p) = ⊤
  · rw [hI, ENNReal.mul_top (ENNReal.inv_ne_zero.2 hV1)]; exact le_top
  have hmeas : AEStronglyMeasurable (fun x ↦ Book.Ch02.vecNorm (F x) ^ p) (volume.restrict (cube 0 k)) := by
    have hc : Continuous fun v : Vec d ↦ Book.Ch02.vecNorm v ^ p := by
      exact (continuous_norm.comp (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).symm.continuous).rpow_const
        fun _ ↦ Or.inr (by linarith)
    exact hc.comp_aestronglyMeasurable hF.aestronglyMeasurable
  have hg : IntegrableOn (fun x ↦ Book.Ch02.vecNorm (F x) ^ p) (cube 0 k) :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas
      (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)).1 hI
  have hcell := (cube_cellPartition (d := d) hk 0).2.1
  have h1 : (cellAvg (cellIndex d n k) fun y ↦
        Book.Ch02.vecNorm (volumeAverageVec (cube (latticePt n y.1) n) F) ^ p) ≤
      cellAvg (cellIndex d n k) fun y ↦ volumeAverage (cube (0 + (3 : ℝ) ^ n • fun i ↦ (y.1 i : ℝ)) n)
        fun x ↦ Book.Ch02.vecNorm (F x) ^ p := by
    have := (finite_cellIndex_of_le (d := d) hk).fintype
    unfold cellAvg
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ ?_) (Nat.cast_nonneg _)
    obtain ⟨c0, c1⟩ := lipec_volume_cube (0 + (3 : ℝ) ^ n • fun i ↦ (y.1 i : ℝ)) n
    rw [zero_add] at c0 c1 ⊢
    have hsub := hcell y.1 y.2
    rw [zero_add] at hsub
    exact lipec_average_pow_le c0 c1 (hF.mono_set hsub) hp (hg.mono_set hsub)
  have h2 := volumeAverage_cube_eq_cellAvg hk 0 (hg : IntegrableOn _ (cube 0 k))
  rw [← h2] at h1
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [volumeAverage, ENNReal.ofReal_mul (inv_nonneg.2 ENNReal.toReal_nonneg), ENNReal.ofReal_inv_of_pos
      (ENNReal.toReal_pos hV0 hV1), ENNReal.ofReal_toReal hV1,
    ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall fun x ↦
      Real.rpow_nonneg (norm_nonneg _) _)]

end LagrangianIntermittency.Peclet
