module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Prelim.Defs.Seminorms
public import QuenchedIntermittency.Lower.Cells.Index
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import QuenchedIntermittency.Lower.Main.Overlap
import QuenchedIntermittency.Window.Lower.Main.Average
import ScalarMultifractal.WeightedRecursion.Averages

/-! # Averages over the cells of a cell (Section 11.3)

Source: `sections/11-increments.tex`, proof of Proposition 11.4, "Step 4: conclusion". Elementary facts:
the windows of the intermediate cells overlap a bounded number of times, and a lower
bound of a moment in one direction is stable under a small perturbation. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open AnomalousScaling IntermittentField QuenchedIntermittency
open QuenchedIntermittency.Window
open scoped ENNReal

namespace ScalarMultifractal.Viscous

variable {d : ℕ}

/-- The window of a cell of a cell `x + □_l` is contained in `x + □_{l+1}`. -/
theorem window_subset {k l r : ℤ} (hr : r ≤ l) {w y : Fin d → ℤ} (hy : y ∈ lowCellsOf k l w) :
    cube (latticePt k y) r ⊆ cube (latticePt l w) (l + 1) :=
  (TwoLevel.chainA_cube_subset _ hr).trans (WeightedRecursion.cube_subset_cube_succ hy)

/-- **Finite overlap.** The sum over the cells `y` of scale `k` of a cell of scale `l` of the averages over
the windows `y + □_{k+b}` is at most `3^d` times their number times the average over `x + □_{l+1}`. -/
theorem sum_window_average_le {k l : ℤ} {b : ℕ} (hb : k + b ≤ l) (w : Fin d → ℤ) {f : Vec d → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hint : IntegrableOn f (cube (latticePt l w) (l + 1))) :
    ∑ y ∈ (lowCellsOf_finite (show k ≤ l by omega) w).toFinset, volumeAverage (cube (latticePt k y) (k + b)) f ≤
      3 ^ d * (lowCellsOf k l w).ncard * volumeAverage (cube (latticePt l w) (l + 1)) f := by
  have hkl : k ≤ l := by omega
  have hsub : ∀ y ∈ (lowCellsOf_finite hkl w).toFinset,
      cube (latticePt k y) (k + b) ⊆ cube (latticePt l w) (l + 1) :=
    fun y hy ↦ window_subset hb ((lowCellsOf_finite hkl w).mem_toFinset.1 hy)
  have h := qilowC_grid_window_integrals k b _ hsub hint hf
  have hI : 0 ≤ ∫ x in cube (latticePt l w) (l + 1), f x := integral_nonneg hf
  have hcard : ((lowCellsOf k l w).ncard : ℝ) = ((3 : ℝ) ^ l / 3 ^ k) ^ d := by
    rw [lowCellsOf_ncard hkl, TwoLevel.ncard_cellIndex_eq_pow hkl, ← zpow_sub₀ three_ne_zero]
    push_cast
    rw [mul_comm, pow_mul, ← zpow_natCast (3 : ℝ) (l - k).toNat, Int.toNat_of_nonneg (by omega)]
  simp only [volumeAverage, TwoLevel.chain_volume_cube, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [hcard, zpow_add₀ three_ne_zero, zpow_add₀ three_ne_zero, zpow_one, zpow_natCast]
  simp only [mul_pow, div_pow, mul_inv]
  field_simp

/-- Chebyshev's inequality for a count. -/
theorem card_filter_lt_mul_le {ι : Type*} (T : Finset ι) {g : ι → ℝ} (hg : ∀ i ∈ T, 0 ≤ g i) (a : ℝ)
    [DecidablePred fun i ↦ a < g i] : ((T.filter fun i ↦ a < g i).card : ℝ) * a ≤ ∑ i ∈ T, g i := by
  rw [← nsmul_eq_mul]
  refine (Finset.card_nsmul_le_sum _ _ a fun i hi ↦ (Finset.mem_filter.1 hi).2.le).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ ↦ hg i hi

/-- **Perturbation of a moment in one direction.** If the average of `|v · Y|^p` is at least `a^p S` and the one of
`|X - Y|^p` is at most `b^p S`, then the average of `|v · X|^p` is at least `(a - b)^p S`. -/
theorem directional_moment_sub_le {T : Set (Fin d → ℤ)} (hT : T.Finite) (X Y : T → Vec d) {v : Vec d}
    (hv : vecNorm v = 1) {p a b : ℝ} (hp : 1 ≤ p) (hb : 0 ≤ b) (hab : b ≤ a) {S : ℝ≥0∞} (hS : S ≠ ⊤)
    (h₁ : ENNReal.ofReal (a ^ p) * S ≤ ENNReal.ofReal (cellAvg T fun y ↦ |vecDot v (Y y)| ^ p))
    (h₂ : ENNReal.ofReal (cellAvg T fun y ↦ vecNorm (X y - Y y) ^ p) ≤ ENNReal.ofReal (b ^ p) * S) :
    ENNReal.ofReal ((a - b) ^ p) * S ≤ ENNReal.ofReal (cellAvg T fun y ↦ |vecDot v (X y)| ^ p) := by
  let : Fintype T := hT.fintype
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have ha : 0 ≤ a := hb.trans hab
  have hroot {x : ℝ} (hx : 0 ≤ x) : (x ^ p) ^ (1 / p) = x := by
    rw [one_div, Real.rpow_rpow_inv hx hp0.ne']
  lift S to NNReal using hS
  have hs : (0 : ℝ) ≤ S := S.2
  have hav (g : T → ℝ) (hg : ∀ y, 0 ≤ g y) : 0 ≤ cellAvg T g :=
    div_nonneg (finsum_nonneg hg) (Nat.cast_nonneg _)
  have hX := hav (fun y ↦ |vecDot v (X y)| ^ p) fun _ ↦ by positivity
  have hY := hav (fun y ↦ |vecDot v (Y y)| ^ p) fun _ ↦ by positivity
  have hD := hav (fun y ↦ vecNorm (X y - Y y) ^ p) fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)] at h₁ h₂ ⊢
  have h₁ := (ENNReal.ofReal_le_ofReal_iff hY).1 h₁
  have h₂ := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h₂
  refine ENNReal.ofReal_le_ofReal ?_
  have hmink := qiwinlowB_average_rpow_le hp (fun y ↦ |vecDot v (Y y)| ^ p) (fun y ↦ |vecDot v (X y)| ^ p)
    (fun y ↦ vecNorm (X y - Y y) ^ p) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) fun y ↦ by
      rw [hroot (abs_nonneg _), hroot (abs_nonneg _), hroot (vecNorm_nonneg _)]
      have e : vecDot v (Y y) = vecDot v (X y) - vecDot v (X y - Y y) := by
        simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_sub_cancel]
      rw [e]
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      simpa only [hv, one_mul] using abs_vecDot_le_vecNorm_mul_vecNorm v (X y - Y y)
  simp only [← Nat.card_eq_fintype_card, ← finsum_eq_sum_of_fintype] at hmink
  change cellAvg T _ ^ (1 / p) ≤ cellAvg T _ ^ (1 / p) + cellAvg T _ ^ (1 / p) at hmink
  have r₁ := Real.rpow_le_rpow (by positivity) h₁ (one_div_nonneg.2 hp0.le)
  have r₂ := Real.rpow_le_rpow hD h₂ (one_div_nonneg.2 hp0.le)
  rw [Real.mul_rpow (by positivity) hs, hroot ha] at r₁
  rw [Real.mul_rpow (by positivity) hs, hroot hb] at r₂
  have h : (a - b) * (S : ℝ) ^ (1 / p) ≤ (cellAvg T fun y ↦ |vecDot v (X y)| ^ p) ^ (1 / p) := by
    linarith only [hmink, r₁, r₂]
  have h' := Real.rpow_le_rpow (mul_nonneg (sub_nonneg.2 hab) (by positivity)) h hp0.le
  rwa [Real.mul_rpow (sub_nonneg.2 hab) (by positivity), one_div, Real.rpow_inv_rpow hs hp0.ne',
    Real.rpow_inv_rpow hX hp0.ne'] at h'

end ScalarMultifractal.Viscous
