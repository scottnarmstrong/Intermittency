module

public import AnomalousScaling.Weighted.Defs.Window
public import AnomalousScaling.Ext.Increment.PointValues
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.Ext.Increment.Geometry
import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Window.Objects

/-!
# The increment observable at a bottom window

The observable of AZ Section 14.4 and its deterministic Hölder bound from
the proof of Lemma 14.17.
-/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support

namespace AnomalousScaling

variable {d : ℕ}

/-- The window average of the order-`p` normalized increments. -/
@[expose] noncomputable def windowIncrementMoment (n : ℤ) (ϑ : cube (0 : Vec d) 0)
    (r : ℝ) (e' : Vec d) (p : ℝ) (V : Root.Window d) (f : Vec d → ℝ) : ℝ :=
  cellAvg (cellIndex d n (V.scale - 2)) fun y ↦
    let x := V.centre + (latticePt n y + (3 : ℝ) ^ n • ϑ.1)
    |(f (matVecMul (V.rot : Mat d) (x + r • e')) -
       f (matVecMul (V.rot : Mat d) x)) / r| ^ p

/-- At bottom scales the normalized increment is bounded by the Hölder envelope times 27. -/
theorem windowIncrementMoment_le_of_baseHolder {n l : ℤ} (hn : n + 2 ≤ l)
    {h : ℕ} (hh : 4 ≤ h) (hgap : l - n ≤ 2 * (h : ℤ) + 1)
    (ϑ : cube (0 : Vec d) 0) {r : ℝ}
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
    {e' : Vec d} (he' : vecNorm e' = 1) {p K : ℝ} (hp : 0 ≤ p) (hK : 0 ≤ K)
    {f : Vec d → ℝ}
    (hf : HolderSeminormBoundOn (cube (0 : Vec d) (l - 1)) (1 - (h : ℝ)⁻¹)
      (K * (3 : ℝ) ^ ((h : ℝ)⁻¹ * l)) f) :
    windowIncrementMoment n ϑ r e' p (Weighted.baseWindow d l) f ≤ (27 * K) ^ p := by
  classical
  let s := cellIndex d n (l - 2)
  let : Fintype s := (finite_cellIndex d n (l - 2)).fintype
  let β := (h : ℝ)⁻¹
  have hhR : (4 : ℝ) ≤ h := by exact_mod_cast hh
  have hh₀ : 0 < (h : ℝ) := by linarith only [hhR]
  have hβ : 0 ≤ β := inv_nonneg.2 hh₀.le
  have hα : 0 ≤ 1 - β :=
    sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith only [hhR]))
  have hr₀ : 0 < r := (zpow_pos three_pos _).trans hr.1
  have hpow : ((3 : ℝ) ^ l / r) ^ β ≤ 27 := by
    have hratio : (3 : ℝ) ^ l / r ≤ 3 ^ (l - n + 2) := by
      calc
        _ ≤ (3 : ℝ) ^ l / 3 ^ (n - 2) := div_le_div_of_nonneg_left (by positivity)
          (zpow_pos three_pos _) hr.1.le
        _ = _ := by rw [← zpow_sub₀ three_ne_zero]; congr 1; omega
    refine (Real.rpow_le_rpow (by positivity) hratio hβ).trans ?_
    rw [← Real.rpow_intCast, ← Real.rpow_mul three_pos.le]
    have h3 : ((l - n + 2 : ℤ) : ℝ) * β ≤ 3 := by
      have hhgap : (l : ℝ) - n ≤ 2 * (h : ℝ) + 1 := by exact_mod_cast hgap
      push_cast
      change ((l : ℝ) - n + 2) * (h : ℝ)⁻¹ ≤ 3
      rw [← div_eq_mul_inv, div_le_iff₀ hh₀]
      linarith only [hhgap, hhR]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) h3).trans_eq (by norm_num)
  let x (y : s) := latticePt n y + (3 : ℝ) ^ n • ϑ.1
  have hcell (y : s) : |(f (x y + r • e') - f (x y)) / r| ≤ 27 * K := by
    have hmem := inc_endpoints_subcubes hn (z := 0) (z' := y.1)
      (by simpa only [sub_zero] using y.2) ϑ hr he'
    rw [TwoLevel.latticePt_zero] at hmem
    have h := hf (x y + r • e') hmem.2.2.1 (x y) hmem.2.1
    rw [Real.norm_eq_abs, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr₀.le] at h
    have hdist : r * ‖e'‖ ≤ r :=
      mul_le_of_le_one_right hr₀.le ((norm_le_vecNorm e').trans_eq he')
    rw [abs_div, abs_of_pos hr₀]
    calc
      _ ≤ (K * (3 : ℝ) ^ (β * l) * r ^ (1 - β)) / r :=
        div_le_div_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hdist hα) (by positivity))) hr₀.le
      _ = K * ((3 : ℝ) ^ l / r) ^ β := by
        rw [Real.div_rpow (by positivity) hr₀.le, ← Real.rpow_intCast, ← Real.rpow_mul three_pos.le,
          mul_comm (l : ℝ) β, Real.rpow_sub hr₀, Real.rpow_one]
        field_simp [hr₀.ne', (Real.rpow_pos_of_pos hr₀ β).ne']
      _ ≤ _ := (mul_le_mul_of_nonneg_left hpow hK).trans_eq (mul_comm _ _)
  change cellAvg s (fun y ↦
    |(f (matVecMul (1 : Mat d) (0 + x y + r • e')) -
        f (matVecMul (1 : Mat d) (0 + x y))) / r| ^ p) ≤ _
  simp only [show ∀ z : Vec d, matVecMul (1 : Mat d) z = z from Matrix.one_mulVec, zero_add,
    cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (Real.rpow_nonneg (by positivity) _) ?_
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using
    (Finset.sum_le_sum fun y (_ : y ∈ (Finset.univ : Finset s)) ↦
      Real.rpow_le_rpow (abs_nonneg _) (hcell y) hp)

end AnomalousScaling
