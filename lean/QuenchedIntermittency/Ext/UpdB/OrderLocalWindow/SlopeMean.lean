module

public import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.SlopeSum
public import QuenchedIntermittency.Window.Lower.Net.Points
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Block.Decoupling.Reindex
import IntermittentField.Genealogy.Descent.Average
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # The slope sum averaged over the localization points

Section 11, Step 8.4 (`12-order.tex:507`): as the cells `U_v`, `v ∈ 𝒱`, fill at least the fraction `c_d` of
the inner cube, the mean over `v` of the slope sums is at most `C ∑_n 3^{-n} e_{s-n}`, with `e_k` the expected
average deviation over all the cells of scale `k` of the inner cube. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.OrderLocalWindow

variable {d : ℕ}

private theorem lowCellsOf_zero {k l : ℤ} (hk : k ≤ l) : lowCellsOf k l (0 : Fin d → ℤ) = cellIndex d k l := by
  have h0 : dcScale k l (0 : Fin d → ℤ) = 0 := by
    have h := dcScale_sub k l (0 : Fin d → ℤ) 0
    rwa [sub_self, sub_self] at h
  have h : (fun z : Fin d → ℤ ↦ z + dcScale k l 0) = id := by
    funext z
    rw [h0, add_zero, id]
  rw [lowCellsOf_eq_image hk, h, Set.image_id]

/-- The averages over the cells of the localization points are controlled by the average over the inner
cube. -/
theorem average_points_le (hd : 2 ≤ d) {k l s : ℤ} (hk : k ≤ s) (hs : s ≤ l - 5)
    (hbig : 40 * qiwinlowA_radius d ≤ 3 ^ (l - 5 - s).toNat) (uJ : Fin d → ℤ)
    [Fintype (qiwinlowA_points l s 0 uJ)] (f : (Fin d → ℤ) → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (∑ z : qiwinlowA_points l s 0 uJ, cellAvg (lowCellsOf k s z.1) fun y ↦ f y) /
        Fintype.card (qiwinlowA_points l s 0 uJ) ≤
      5 / 4 * (qiwinlowA_density d)⁻¹ * cellAvg (cellIndex d k l) fun y ↦ f y := by
  have hρ := qiwinlowA_density_pos d
  have h := qiwinlowA_average hd hk hs hbig 0 uJ f hf
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card, ← le_div_iff₀' hρ] at h
  refine h.trans ?_
  rw [div_eq_inv_mul, mul_comm (5 / 4 : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hρ.le)
  set F := {y : Fin d → ℤ | latticePt k y ∈ lowFarRegion l 0 uJ}
  have hsub : F ⊆ cellIndex d k l := by
    rw [← lowCellsOf_zero (by omega : k ≤ l)]
    change {y : Fin d → ℤ | latticePt k y ∈ lowFarRegion l 0 uJ} ⊆ _
    rw [qiwinlowA_farCells]
    exact Set.iUnion₂_subset fun u hu y hy ↦ qiwinlowA_farCube_subset hu hy
  have hfin := finite_cellIndex d k l
  have hcard := qiwinlowA_farCells_card hd (show k ≤ l - 5 by omega) 0 uJ
  have hpos : (0 : ℝ) < (cellIndex d k l).ncard := by
    rw [← lowCellsOf_ncard (show k ≤ l by omega) 0]
    exact_mod_cast lowCellsOf_ncard_pos (show k ≤ l by omega) (0 : Fin d → ℤ)
  have hsum : ∑ᶠ y ∈ F, f y ≤ ∑ᶠ y ∈ cellIndex d k l, f y := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (hfin.subset hsub), finsum_mem_eq_finite_toFinset_sum _ hfin]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Set.Finite.toFinset_subset_toFinset.2 hsub)
      fun y _ _ ↦ hf y
  have hG : 0 ≤ ∑ᶠ y ∈ cellIndex d k l, f y := finsum_nonneg fun y ↦ finsum_nonneg fun _ ↦ hf y
  rw [cellAvg, cellAvg, finsum_set_coe_eq_finsum_mem F (f := f),
    finsum_set_coe_eq_finsum_mem (cellIndex d k l) (f := f), Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  calc _ ≤ (∑ᶠ y ∈ cellIndex d k l, f y) / (4 / 5 * (cellIndex d k l).ncard) :=
        div_le_div₀ hG hsum (by positivity) hcard
    _ = _ := by field_simp

/-- The slope sum of a cell of the window is almost everywhere measurable. -/
theorem aemeasurable_slopeSum [NeZero d] (M : ABKModel d) {m s : ℤ} (z : Fin d → ℤ)
    (hsub : cube (latticePt s z) s ⊆ cube 0 m) (ζ : Vec d) :
    AEMeasurable (slopeSum M m s ζ z) M.P.toMeasure := by
  have hcont : Continuous fun B : Mat d ↦ vecNorm (matVecMul B ζ - ζ) ^ 2 := by
    unfold vecNorm matVecMul
    fun_prop
  refine AEMeasurable.tsum fun n ↦ ((gndesc_aemeasurable_cellAvg
    (lowCellsOf_finite (show s - n ≤ s by omega) z) fun y ↦ hcont.measurable.comp_aemeasurable
      (gndesc_aemeasurable_cubeMatrix M m 0 (cube_isDomain _ _).1.measurableSet ?_)).ennreal_ofReal).const_mul _
  obtain ⟨y', hy', he⟩ :=
    (Set.ext_iff.1 (lowCellsOf_eq_image (show s - n ≤ s by omega) z) y.1).1 y.2
  have he : y' + dcScale (s - n) s z = y.1 := he
  rw [← he, latticePt_add_lowShift (show s - n ≤ s by omega)]
  exact ((cube_cellPartition (show s - n ≤ s by omega) (latticePt s z)).2.1 y' hy').trans hsub

/-- The mean over the localization points of the slope sums. -/
theorem lintegral_average_slopeSum_le [NeZero d] (hd : 2 ≤ d) (M : ABKModel d) {l s : ℤ} (hs : s ≤ l - 5)
    (hbig : 40 * qiwinlowA_radius d ≤ 3 ^ (l - 5 - s).toNat) (uJ : Fin d → ℤ)
    [Fintype (qiwinlowA_points l s 0 uJ)] (ζ : Vec d) :
    (∫⁻ ω, (∑ z : qiwinlowA_points l s 0 uJ, slopeSum M (l + 2) s ζ z.1 ω) /
        (Fintype.card (qiwinlowA_points l s 0 uJ) : ℝ≥0∞) ∂M.P.toMeasure) ≤
      ENNReal.ofReal (5 / 4 * (qiwinlowA_density d)⁻¹) * ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℤ))) *
        ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (s - n) l) fun y ↦
          cellDeviation M (l + 2) (s - n) ζ ω y) ∂M.P.toMeasure := by
  have hρ := qiwinlowA_density_pos d
  have hcont : Continuous fun B : Mat d ↦ vecNorm (matVecMul B ζ - ζ) ^ 2 := by
    unfold vecNorm matVecMul
    fun_prop
  have hmeas (n : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal (cellAvg (cellIndex d (s - n) l) fun y ↦
      cellDeviation M (l + 2) (s - n) ζ ω y)) M.P.toMeasure := by
    have hk : s - n ≤ l := by omega
    refine (gndesc_aemeasurable_cellAvg (finite_cellIndex d _ _) fun y ↦
      hcont.measurable.comp_aemeasurable (gndesc_aemeasurable_cubeMatrix M (l + 2) 0
        (cube_isDomain _ _).1.measurableSet ?_)).ennreal_ofReal
    have h := (cube_cellPartition hk (0 : Vec d)).2.1 y.1 y.2
    rw [zero_add] at h
    exact h.trans (TwoLevel.chainA_cube_subset 0 (by omega))
  have hswap : ENNReal.ofReal (5 / 4 * (qiwinlowA_density d)⁻¹) * ∑' n : ℕ,
      ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℤ))) * ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (s - n) l)
        fun y ↦ cellDeviation M (l + 2) (s - n) ζ ω y) ∂M.P.toMeasure =
      ∫⁻ ω, ENNReal.ofReal (5 / 4 * (qiwinlowA_density d)⁻¹) * ∑' n : ℕ,
        ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℤ))) * ENNReal.ofReal (cellAvg (cellIndex d (s - n) l)
          fun y ↦ cellDeviation M (l + 2) (s - n) ζ ω y) ∂M.P.toMeasure := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_tsum fun n ↦ (hmeas n).const_mul _]
    exact congrArg _ (tsum_congr fun n ↦ (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm)
  rw [hswap]
  refine lintegral_mono fun ω ↦ ?_
  simp only [slopeSum]
  rw [← Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable, div_eq_mul_inv, ← ENNReal.tsum_mul_right,
    ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n ↦ ?_
  have h := average_points_le hd (show s - n ≤ s by omega) hs hbig uJ
    (cellDeviation M (l + 2) (s - n) ζ ω) (cellDeviation_nonneg M _ _ ζ ω)
  have hN : Nonempty (qiwinlowA_points l s (0 : Fin d → ℤ) uJ) := by
    have h0 := qiwinlowA_points_card hd hs hbig (0 : Fin d → ℤ) uJ
    have h1 : (0 : ℝ) < ((qiwinlowA_points l s (0 : Fin d → ℤ) uJ).ncard : ℝ) :=
      (mul_pos hρ (by positivity)).trans_le h0
    exact Set.nonempty_coe_sort.2 ((Set.ncard_pos (qiwinlowA_points_finite hs 0 uJ)).1
      (by exact_mod_cast h1))
  have hc : (0 : ℝ) < Fintype.card (qiwinlowA_points l s (0 : Fin d → ℤ) uJ) :=
    Nat.cast_pos.2 Fintype.card_pos
  have h2 (z : Fin d → ℤ) : 0 ≤ cellAvg (lowCellsOf (s - n) s z) fun y ↦
      cellDeviation M (l + 2) (s - n) ζ ω y :=
    div_nonneg (finsum_nonneg fun _ ↦ cellDeviation_nonneg M _ _ ζ ω _) (Nat.cast_nonneg _)
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ h2 _, mul_assoc, mul_left_comm
    (ENNReal.ofReal (5 / 4 * _)), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hc,
    ← ENNReal.ofReal_mul (Finset.sum_nonneg fun z _ ↦ h2 _),
    ← ENNReal.ofReal_mul (p := 5 / 4 * (qiwinlowA_density d)⁻¹) (by positivity), ← div_eq_mul_inv]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal h)

end QuenchedIntermittency.OrderLocalWindow
