module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Exponents.Quenched.Cells
import IntermittentField.Inviscid.Cells.Structure
import QuenchedIntermittency.Common.Rates.LogRate
import QuenchedIntermittency.Lower.Cells.Index

/-! # A cell with a large coefficient (Theorem 3.17, Step 6)

On a cell `U ⊆ A_*` the average at the order `t` is at most a constant times that over `A_*`, so the
local lower rate at `P` and the upper rate at `t` force a cell of `U` whose value grows at every rate
below the secant slope (`sections/11-large.tex:64`).
-/

public section

open Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

private theorem qidim_rate_rpow (a : ℝ) (k : ℕ) :
    ENNReal.log (ENNReal.ofReal ((3 : ℝ) ^ (a * ((k : ℝ) + 2)))) *
      ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ) = (a : EReal) := by
  have h : (0 : ℝ) < (3 : ℝ) ^ (a * ((k : ℝ) + 2)) := by positivity
  rw [Common.qicommon_logRate_eq (ENNReal.ofReal_pos.2 h) ENNReal.ofReal_lt_top,
    ENNReal.toReal_ofReal h.le, Real.logb_rpow (by norm_num) (by norm_num),
    mul_div_cancel_right₀ _ (by positivity)]

/-- The average over a subset is at most the average over the whole times the ratio of the sizes. -/
theorem order_cellAvg_subset_le {S T : Set (Fin d → ℤ)} (hS : S.Finite) (hTS : T ⊆ S)
    (hT : 0 < T.ncard) {R : ℝ} (hR : (S.ncard : ℝ) ≤ R * T.ncard) {f : (Fin d → ℤ) → ℝ}
    (hf : ∀ y, 0 ≤ f y) : cellAvg T (fun y ↦ f y) ≤ R * cellAvg S (fun y ↦ f y) := by
  have hT₀ : (0 : ℝ) < T.ncard := by exact_mod_cast hT
  have hS₀ : (0 : ℝ) < S.ncard := by exact_mod_cast hT.trans_le (Set.ncard_le_ncard hTS hS)
  have hle : ∑ y ∈ (hS.subset hTS).toFinset, f y ≤ ∑ y ∈ hS.toFinset, f y :=
    Finset.sum_le_sum_of_subset_of_nonneg (by simpa using hTS) fun y _ _ ↦ hf y
  have h₀ : 0 ≤ ∑ y ∈ hS.toFinset, f y := Finset.sum_nonneg fun y _ ↦ hf y
  rw [quenched_cellAvg_eq (hS.subset hTS) f, quenched_cellAvg_eq hS f, div_le_iff₀ hT₀]
  calc _ ≤ (∑ y ∈ hS.toFinset, f y) / S.ncard * S.ncard := by
        rwa [div_mul_cancel₀ _ hS₀.ne']
    _ ≤ (∑ y ∈ hS.toFinset, f y) / S.ncard * (R * T.ncard) := by gcongr
    _ = _ := by ring

/-- An average over a subset, at the order `P`, against the average over the whole at the order `t`,
under a bound of the values on the subset. -/
private theorem qidim_cellAvg_le {S S₀ : Set (Fin d → ℤ)} (hS₀ : S₀.Finite) (hsub : S ⊆ S₀)
    (hne : 0 < S.ncard) {R : ℝ} (hcard : (S₀.ncard : ℝ) ≤ R * S.ncard) {F : (Fin d → ℤ) → ℝ}
    (hF : ∀ y, 0 ≤ F y) {P t B : ℝ} (ht : 0 ≤ t) (htP : t ≤ P) (hB : ∀ y ∈ S, F y ≤ B) :
    cellAvg S (fun y ↦ F y ^ P) ≤ B ^ (P - t) * (R * cellAvg S₀ (fun y ↦ F y ^ t)) := by
  have hS := hS₀.subset hsub
  obtain ⟨y₀, hy₀⟩ := (Set.ncard_pos hS).1 hne
  have hB0 : 0 ≤ B ^ (P - t) := Real.rpow_nonneg ((hF y₀).trans (hB y₀ hy₀)) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (order_cellAvg_subset_le hS₀ hsub hne hcard fun y ↦ Real.rpow_nonneg (hF y) t) hB0)
  rw [quenched_cellAvg_eq hS fun y ↦ F y ^ P, quenched_cellAvg_eq hS fun y ↦ F y ^ t, ← mul_div_assoc,
    Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y hy ↦ ?_) (Nat.cast_nonneg _)
  rw [← sub_add_cancel P t, Real.rpow_add_of_nonneg (hF y) (sub_nonneg.2 htP) ht, add_sub_cancel_right]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hF y) (hB y (hS.mem_toFinset.1 hy))
    (sub_nonneg.2 htP)) (Real.rpow_nonneg (hF y) t)

/-- The maximal value over the cells of `U` grows at every rate below `(ξ_P - ξ_t)/(P - t)`. -/
theorem qidim_exists_large_cell {m' : ℤ} {z : Fin d → ℤ}
    (hU : cube (latticePt m' z) m' ⊆ cube (0 : Vec d) (-2)) {F : ℤ → (Fin d → ℤ) → ℝ}
    (hF : ∀ n y, 0 ≤ F n y) {P t ξP ξt : ℝ} (ht : 0 ≤ t) (htP : t < P)
    (hP : (ξP : EReal) ≤ lowerLogRate (fun k ↦ ENNReal.ofReal
      (cellAvg {y : Fin d → ℤ | latticePt (-((k : ℤ) + 2)) y ∈ cube (latticePt m' z) m'}
        fun y ↦ F (-((k : ℤ) + 2)) y ^ P)))
    (hT : limsup (fun k : ℕ ↦ ENNReal.log (ENNReal.ofReal
      (cellAvg (cellIndex d (-((k : ℤ) + 2)) (-2)) fun y ↦ F (-((k : ℤ) + 2)) y ^ t)) *
        ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop ≤ (ξt : EReal))
    {q : ℝ} (hq : q < (ξP - ξt) / (P - t)) :
    ∀ᶠ k : ℕ in atTop, ∃ y : Fin d → ℤ,
      latticePt (-((k : ℤ) + 2)) y ∈ cube (latticePt m' z) m' ∧
        (3 : ℝ) ^ (q * ((k : ℝ) + 2)) ≤ F (-((k : ℤ) + 2)) y := by
  have hPt : 0 < P - t := sub_pos.2 htP
  rw [lt_div_iff₀ hPt] at hq
  set ε : ℝ := (ξP - ξt - q * (P - t)) / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith only [hq]
  let R : ℝ := (3 : ℝ) ^ (d * (-2 - m').toNat)
  have h₁ := eventually_lt_of_lt_liminf
    ((EReal.coe_lt_coe_iff.2 (sub_lt_self ξP hε0)).trans_le hP)
  have h₂ := eventually_lt_of_limsup_lt
    (hT.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right ξt hε0)))
  have h₃ : ∀ᶠ k : ℕ in atTop, R < (3 : ℝ) ^ (2 * ε * ((k : ℝ) + 2)) := by
    have : Tendsto (fun k : ℕ ↦ 2 * ε * ((k : ℝ) + 2)) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
    exact ((tendsto_rpow_atTop_of_base_gt_one 3 (by norm_num)).comp this).eventually_gt_atTop R
  filter_upwards [h₁, h₂, h₃, eventually_ge_atTop (-m').toNat] with k h₁ h₂ h₃ hk
  by_contra! hsmall
  have hns : -((k : ℤ) + 2) ≤ m' := by omega
  let S : Set (Fin d → ℤ) := {y | latticePt (-((k : ℤ) + 2)) y ∈ cube (latticePt m' z) m'}
  have hSe : S = lowCellsOf (-((k : ℤ) + 2)) m' z := rfl
  have hfin : (cellIndex d (-((k : ℤ) + 2)) (-2)).Finite :=
    Weighted.finite_cellIndex_window (by omega)
  have hcard : ((cellIndex d (-((k : ℤ) + 2)) (-2)).ncard : ℝ) ≤ R * S.ncard := by
    rw [hSe, lowCellsOf_ncard hns, TwoLevel.ncard_cellIndex_eq_pow (by omega),
      TwoLevel.ncard_cellIndex_eq_pow hns]
    push_cast
    rw [← pow_add, ← mul_add]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left d (by omega))
  have havg := qidim_cellAvg_le hfin (S := S) (fun y hy ↦ ivcells_mem_cellIndex.2 (hU hy))
    (lowCellsOf_ncard_pos hns z) hcard (hF (-((k : ℤ) + 2))) ht htP.le
    (B := (3 : ℝ) ^ (q * ((k : ℝ) + 2))) fun y hy ↦ (hsmall y hy).le
  have hlow : (3 : ℝ) ^ ((ξP - ε) * ((k : ℝ) + 2)) <
      cellAvg S (fun y ↦ F (-((k : ℤ) + 2)) y ^ P) := by
    by_contra h
    exact absurd ((Common.qicommon_logRate_mono (ENNReal.ofReal_le_ofReal (not_lt.1 h)) k).trans_eq
      (qidim_rate_rpow _ k)) (not_le.2 h₁)
  have hupp : cellAvg (cellIndex d (-((k : ℤ) + 2)) (-2)) (fun y ↦ F (-((k : ℤ) + 2)) y ^ t) <
      (3 : ℝ) ^ ((ξt + ε) * ((k : ℝ) + 2)) := by
    by_contra h
    exact absurd ((qidim_rate_rpow _ k).symm.trans_le
      (Common.qicommon_logRate_mono (ENNReal.ofReal_le_ofReal (not_lt.1 h)) k)) (not_le.2 h₂)
  have hR : 0 < R := by positivity
  have hfinal : (3 : ℝ) ^ ((ξP - ε) * ((k : ℝ) + 2)) <
      R * (3 : ℝ) ^ ((q * (P - t) + ξt + ε) * ((k : ℝ) + 2)) := by
    refine (hlow.trans_le havg).trans_le ?_
    calc _ ≤ ((3 : ℝ) ^ (q * ((k : ℝ) + 2))) ^ (P - t) *
          (R * (3 : ℝ) ^ ((ξt + ε) * ((k : ℝ) + 2))) := by gcongr
      _ = _ := by
          rw [← Real.rpow_mul (by norm_num), mul_left_comm, ← Real.rpow_add (by norm_num)]
          congr 2
          ring
  have hmul := mul_lt_mul_of_pos_right h₃
    (show (0 : ℝ) < (3 : ℝ) ^ ((q * (P - t) + ξt + ε) * ((k : ℝ) + 2)) by positivity)
  rw [← Real.rpow_add (by norm_num)] at hmul
  refine absurd (hfinal.trans hmul) (not_lt.2 (le_of_eq ?_))
  congr 1
  rw [hε]
  ring

/-- The largest value over the cells of `U` has lower rate at least `(ξ_P - ξ_t)/(P - t)`, if the
local lower rate at the order `P` is at least `ξ_P` and the upper rate over `A_*` at the order `t` is
at most `ξ_t` ((e.ord9.max), `sections/12-order.tex:573-576`). -/
theorem qidim_secant_le_max_rate {m' : ℤ} {z : Fin d → ℤ}
    (hU : cube (latticePt m' z) m' ⊆ cube (0 : Vec d) (-2)) {F : ℤ → (Fin d → ℤ) → ℝ}
    (hF : ∀ n y, 0 ≤ F n y) {P t ξP ξt : ℝ} (ht : 0 ≤ t) (htP : t < P)
    (hP : (ξP : EReal) ≤ lowerLogRate (fun k ↦ ENNReal.ofReal
      (cellAvg {y : Fin d → ℤ | latticePt (-((k : ℤ) + 2)) y ∈ cube (latticePt m' z) m'}
        fun y ↦ F (-((k : ℤ) + 2)) y ^ P)))
    (hT : limsup (fun k : ℕ ↦ ENNReal.log (ENNReal.ofReal
      (cellAvg (cellIndex d (-((k : ℤ) + 2)) (-2)) fun y ↦ F (-((k : ℤ) + 2)) y ^ t)) *
        ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop ≤ (ξt : EReal)) :
    (((ξP - ξt) / (P - t) : ℝ) : EReal) ≤ lowerLogRate (fun k ↦
      ⨆ y ∈ {y : Fin d → ℤ | latticePt (-((k : ℤ) + 2)) y ∈ cube (latticePt m' z) m'},
        ENNReal.ofReal (F (-((k : ℤ) + 2)) y)) := by
  refine EReal.ge_of_forall_gt_iff_ge.1 fun q hq ↦ le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [qidim_exists_large_cell hU hF ht htP hP hT (EReal.coe_lt_coe_iff.1 hq)]
    with k ⟨y, hyU, hy⟩
  rw [← qidim_rate_rpow q k]
  exact Common.qicommon_logRate_mono ((ENNReal.ofReal_le_ofReal hy).trans
    (le_iSup₂ (f := fun y (_ : y ∈ {y : Fin d → ℤ | latticePt (-((k : ℤ) + 2)) y ∈
      cube (latticePt m' z) m'}) ↦ ENNReal.ofReal (F (-((k : ℤ) + 2)) y)) y hyU)) k

/-- Below the lower rate of the largest value over a set of cells, some cell of the set has a value
of that size at all large depths. -/
theorem qidim_exists_of_lt_max_rate {S : ℕ → Set (Fin d → ℤ)} {F : ℕ → (Fin d → ℤ) → ℝ}
    {b q : ℝ} (hb : (b : EReal) ≤ lowerLogRate (fun k ↦ ⨆ y ∈ S k, ENNReal.ofReal (F k y)))
    (hq : q < b) :
    ∀ᶠ k : ℕ in atTop, ∃ y ∈ S k, (3 : ℝ) ^ (q * ((k : ℝ) + 2)) ≤ F k y := by
  filter_upwards [eventually_lt_of_lt_liminf ((EReal.coe_lt_coe_iff.2 hq).trans_le hb)] with k hk
  by_contra! h
  refine absurd ((Common.qicommon_logRate_mono (iSup₂_le fun y hy ↦ ?_) k).trans_eq
    (qidim_rate_rpow q k)) (not_le.2 hk)
  exact ENNReal.ofReal_le_ofReal (h y hy).le

end

end QuenchedIntermittency
