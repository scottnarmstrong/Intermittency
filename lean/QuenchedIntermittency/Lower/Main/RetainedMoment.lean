module

public import QuenchedIntermittency.Lower.Cells.Index
import QuenchedIntermittency.Common.Rates.PowerMean
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion

/-! # The retained-cell moment

The retained slopes in the conclusion of the proof of Theorem 3.1
(`05-lower.tex:42`) are extended by zero before applying Jensen.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency

/-- The fine-cell moment inherits any lower bound for the weighted (p)-moment
of the retained slopes, using the equal volume of the parent cells. -/
theorem qilowC_retained_moment_of_slope_moment {d : ℕ} [NeZero d] {n l m' : ℤ}
    (hnl : n ≤ l) (hlm : l ≤ m') (y : Fin d → ℤ)
    (G : Finset (Fin d → ℤ)) (hG : (G : Set (Fin d → ℤ)) ⊆ lowCellsOf l m' y)
    (r F : (Fin d → ℤ) → ℝ) (hr : ∀ q, 0 ≤ r q) (hF : ∀ z, 0 ≤ F z)
    {p a Y : ℝ} (ha : 0 ≤ a) (S : ℝ≥0∞)
    (hmass : Y ≤ (∑ q ∈ G, r q ^ p) / ((lowCellsOf l m' y).ncard : ℝ))
    (hcell : ∀ q ∈ G, ENNReal.ofReal (a * r q ^ p) * S ≤
      ENNReal.ofReal (cellAvg (lowCellsOf n l q) fun z ↦ F z.1)) :
    ENNReal.ofReal (a * Y) * S ≤
      ENNReal.ofReal (cellAvg (lowCellsOf n m' y) fun z ↦ F z.1) := by
  classical
  let I := lowCellsOf l m' y
  let J := lowCellsOf n m' y
  let A := lowCellsOf (d := d) n l
  have hI : I.Finite := lowCellsOf_finite hlm y
  have hJ : J.Finite := lowCellsOf_finite (hnl.trans hlm) y
  have hsub (q : I) : A q.1 ⊆ J := by
    have hq : q.1 ∈ lowCellsOf l m' y := q.2
    rw [lowCellsOf_eq_image hlm y] at hq
    obtain ⟨i, hi, he⟩ := hq
    intro z hz
    change latticePt n z ∈ cube (latticePt l q.1) l at hz
    rw [← he, latticePt_add_lowShift hlm] at hz
    exact (cube_cellPartition hlm (latticePt m' y)).2.1 i hi hz
  let N := (cellIndex d n l).ncard
  have hcard (q : Fin d → ℤ) : (A q).ncard = N := lowCellsOf_ncard hnl q
  have hcardJ : (J.ncard : ℝ) = I.ncard * N := by
    have H : (lowCellsOf n m' y).ncard = (lowCellsOf l m' y).ncard * (cellIndex d n l).ncard := by
        rw [lowCellsOf_ncard (hnl.trans hlm), lowCellsOf_ncard hlm,
          TwoLevel.ncard_cellIndex_eq_pow (hnl.trans hlm), TwoLevel.ncard_cellIndex_eq_pow hlm,
          TwoLevel.ncard_cellIndex_eq_pow hnl]
        rw [← pow_add, ← Nat.mul_add, show (m' - n).toNat = (m' - l).toNat + (l - n).toNat by omega]
    exact_mod_cast H
  have havg (C : Set (Fin d → ℤ)) (hC : C.Finite) :
      cellAvg C (fun z ↦ F z.1) = (∑ z ∈ hC.toFinset, F z) / (C.ncard : ℝ) := by
    simp only [cellAvg, finsum_set_coe_eq_finsum_mem (f := F), Nat.card_coe_set_eq,
      finsum_mem_eq_finite_toFinset_sum _ hC]
  have htotal :
      (∑ q ∈ G, cellAvg (A q) (fun z ↦ F z.1)) / (I.ncard : ℝ) ≤
        cellAvg J (fun z ↦ F z.1) := by
    simp only [havg (A _) (lowCellsOf_finite hnl _), hcard, ← Finset.sum_div, div_div, hcardJ,
      havg J hJ, mul_comm (N : ℝ)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ ↦ hF z)
      intro z hz
      obtain ⟨q, hq, hz⟩ := Finset.mem_biUnion.1 hz
      exact (hJ.mem_toFinset).2 (hsub ⟨q, hG hq⟩ (((lowCellsOf_finite hnl q).mem_toFinset).1 hz))
    · intro q _ q' _ hne
      simpa only [Set.Finite.disjoint_toFinset] using lowCellsOf_disjoint n l hne
  calc
    ENNReal.ofReal (a * Y) * S ≤
        ENNReal.ofReal (a * ((∑ q ∈ G, r q ^ p) / (I.ncard : ℝ))) * S :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmass ha)) le_rfl
    _ = ENNReal.ofReal ((I.ncard : ℝ)⁻¹) *
        ∑ q ∈ G, ENNReal.ofReal (a * r q ^ p) * S := by
      rw [show a * ((∑ q ∈ G, r q ^ p) / (I.ncard : ℝ)) =
        (I.ncard : ℝ)⁻¹ * ∑ q ∈ G, a * r q ^ p by rw [← Finset.mul_sum]; ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun q _ ↦ mul_nonneg ha (Real.rpow_nonneg (hr q) _)),
        mul_assoc, Finset.sum_mul]
    _ ≤ ENNReal.ofReal ((I.ncard : ℝ)⁻¹) *
        ∑ q ∈ G, ENNReal.ofReal (cellAvg (A q) (fun z ↦ F z.1)) :=
      mul_le_mul' le_rfl (Finset.sum_le_sum hcell)
    _ = ENNReal.ofReal ((∑ q ∈ G, cellAvg (A q) (fun z ↦ F z.1)) / (I.ncard : ℝ)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ ↦ by
        rw [havg _ (lowCellsOf_finite hnl q)]
        exact div_nonneg (Finset.sum_nonneg fun z _ ↦ hF z) (Nat.cast_nonneg _)),
        ← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal htotal

/-- A second-moment bound for the retained slopes implies a fine-cell
moment bound when each retained cell supplies its local lower estimate. -/
theorem qilowC_retained_moment {d : ℕ} [NeZero d] {n l m' : ℤ}
    (hnl : n ≤ l) (hlm : l ≤ m') (y : Fin d → ℤ)
    (G : Finset (Fin d → ℤ)) (hG : (G : Set (Fin d → ℤ)) ⊆ lowCellsOf l m' y)
    (r F : (Fin d → ℤ) → ℝ) (hr : ∀ q, 0 ≤ r q) (hF : ∀ z, 0 ≤ F z)
    {p a Y : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) (hY : 0 ≤ Y) (S : ℝ≥0∞)
    (hmass : Y ≤ (∑ q ∈ G, r q ^ 2) / ((lowCellsOf l m' y).ncard : ℝ))
    (hcell : ∀ q ∈ G, ENNReal.ofReal (a * r q ^ p) * S ≤
      ENNReal.ofReal (cellAvg (lowCellsOf n l q) fun z ↦ F z.1)) :
    ENNReal.ofReal (a * Y ^ (p / 2)) * S ≤
      ENNReal.ofReal (cellAvg (lowCellsOf n m' y) fun z ↦ F z.1) := by
  classical
  let I := lowCellsOf l m' y
  let R (q : I) := if q.1 ∈ G then r q.1 else 0
  have hp0 : 0 < p := by linarith only [hp]
  have hI : I.Finite := lowCellsOf_finite hlm y
  have hsum (t : ℝ) (ht : t ≠ 0) :
      cellAvg I (fun q ↦ R q ^ t) = (∑ q ∈ G, r q ^ t) / (I.ncard : ℝ) := by
    let B (q : Fin d → ℤ) := if q ∈ G then r q ^ t else 0
    have H (q : I) : R q ^ t = B q.1 := by
      by_cases hq : q.1 ∈ G <;> simp [R, B, hq, Real.zero_rpow ht]
    simp only [cellAvg, H, finsum_set_coe_eq_finsum_mem (f := B), Nat.card_coe_set_eq]
    rw [finsum_mem_eq_finite_toFinset_sum _ hI]
    congr 1
    rw [← Finset.sum_filter]
    congr 1
    ext q
    simp only [Set.Finite.mem_toFinset, Finset.mem_filter]
    exact ⟨And.right, fun h ↦ ⟨hG h, h⟩⟩
  have hjensen := Common.qicommon_cellAvg_rpow_le I R
    (fun q ↦ by by_cases hq : q.1 ∈ G <;> simp [R, hq, hr]) (by norm_num : (0 : ℝ) < 2) hp
  rw [hsum 2 (by norm_num), hsum p hp0.ne'] at hjensen
  simp only [Real.rpow_two] at hjensen
  have hpower := (Real.rpow_le_rpow hY hmass (show 0 ≤ p / 2 by positivity)).trans hjensen
  exact qilowC_retained_moment_of_slope_moment hnl hlm y G hG r F hr hF ha S hpower hcell

end QuenchedIntermittency
