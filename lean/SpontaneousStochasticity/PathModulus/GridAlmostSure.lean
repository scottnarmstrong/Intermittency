module

public import SpontaneousStochasticity.PathModulus.Grid
public import SpontaneousStochasticity.PathModulus.ScaleBounds
import SpontaneousStochasticity.SelectionGrid.Scales
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # The almost-sure bounds on the full sequence of fine time grids -/

public section

namespace SpontaneousStochasticity.PathModulus

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Filter Homogenization MarkovProcess MeasureTheory Set
open Interfaces.Gridselect Interfaces.Lpselect Interfaces.Markov Interfaces.Tight
open scoped ENNReal NNReal

private theorem gridLocalization_exhausts {d : ℕ} (T : ℝ≥0) (w : ContinuousPath (Vec d)) :
    ∃ R : ℕ+, w ∈ modulusGridLocalization T (triadicCube d R) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn w.continuous.continuousOn
  obtain ⟨R, hR⟩ := pow_unbounded_of_one_lt (2 * B) (by norm_num : (1 : ℝ) < 3)
  refine ⟨⟨R + 1, Nat.succ_pos _⟩, ?_⟩
  intro t ht
  change w t ∈ openCube 0 ((3 : ℝ) ^ (R + 1))
  rw [Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball, dist_zero_right]
  refine (hB t ⟨zero_le, ht⟩).trans_lt ((lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr ?_)
  rw [mul_comm]
  exact hR.trans_le (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (Nat.le_succ _))

private theorem gridFailure_summable {d : ℕ} (hd : 2 ≤ d) {gamma c C : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hc : 0 < c) (_hC : 0 < C)
    (k : {m : ℤ // m ≠ 0} → ℕ) (hk : ∀ m, (3 : ℝ) ^ (k m) ≤ C * m.1.natAbs)
    (T : ℝ≥0) :
    (∑' n : ℕ, let m := modulusNegativeScale n
      ENNReal.ofReal (1 + (T : ℝ) / modulusGridTime gamma c m.1 (k m)) *
        ENNReal.ofReal (Real.exp (-(4 * d * m.1.natAbs : ℝ)))) ≠ ⊤ := by
  let r : ℝ := 9 * Real.exp (-(4 * d : ℝ))
  have hr₀ : 0 < r := by dsimp [r]; positivity
  have hr₁ : r < 1 := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have he : (9 : ℝ) < Real.exp (4 * d) :=
      (show (9 : ℝ) ≤ 4 * d + 1 by linarith only [hd']).trans_lt
        (Real.add_one_lt_exp (by positivity))
    dsimp [r]
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_lt_one (Real.exp_pos _)).mpr he
  let D : ℝ := 1 + (T : ℝ) * (36 / c) * C ^ 2
  have hs : Summable (fun n : ℕ => D * (n + 1 : ℝ) ^ 2 * r ^ (n + 1)) := by
    have hs' := (summable_pow_mul_geometric_of_norm_lt_one 2
      (show ‖r‖ < 1 by rw [Real.norm_eq_abs, abs_of_pos hr₀]; exact hr₁)).mul_left D
    simpa only [Nat.cast_add, Nat.cast_one, mul_assoc] using (summable_nat_add_iff 1).mpr hs'
  refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n => ?_)
  let m := modulusNegativeScale n
  let h := modulusGridTime gamma c m.1 (k m)
  have hh : 0 < h := modulusGridTime_pos hc _ _
  have hm : m.1 ≤ 0 := by dsimp [m, modulusNegativeScale]; omega
  have hi := modulusGridTime_inv_le hg hc hm (k m)
  change h⁻¹ ≤ _ at hi
  rw [modulusNegativeScale_natAbs] at hi
  have hk' : (3 : ℝ) ^ (k m) ≤ C * (n + 1 : ℝ) := by
    simpa only [m, modulusNegativeScale_natAbs, Nat.cast_add, Nat.cast_one] using hk m
  have hinv : h⁻¹ ≤ (36 / c) * (3 : ℝ) ^ (2 * (n + 1)) * (C * (n + 1 : ℝ)) ^ 2 :=
    hi.trans (by gcongr)
  have hp : (3 : ℝ) ^ (2 * (n + 1)) = (9 : ℝ) ^ (n + 1) := by
    rw [pow_mul]
    norm_num
  have hnum : 1 + (T : ℝ) / h ≤ D * (n + 1 : ℝ) ^ 2 * (9 : ℝ) ^ (n + 1) := by
    rw [hp] at hinv
    rw [div_eq_mul_inv]
    calc
      _ ≤ 1 + (T : ℝ) * ((36 / c) * (9 : ℝ) ^ (n + 1) * (C * (n + 1 : ℝ)) ^ 2) := by gcongr
      _ ≤ (n + 1 : ℝ) ^ 2 * (9 : ℝ) ^ (n + 1) +
          (T : ℝ) * ((36 / c) * (9 : ℝ) ^ (n + 1) * (C * (n + 1 : ℝ)) ^ 2) := by
        gcongr
        exact one_le_mul_of_one_le_of_one_le
          (one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) n]))
          (one_le_pow₀ (by norm_num))
      _ = _ := by dsimp [D]; ring
  change ENNReal.ofReal (1 + (T : ℝ) / h) *
      ENNReal.ofReal (Real.exp (-(4 * d * m.1.natAbs : ℝ))) ≤ _
  rw [← ENNReal.ofReal_mul (by positivity), modulusNegativeScale_natAbs, Nat.cast_add, Nat.cast_one]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (D * (n + 1 : ℝ) ^ 2 * (9 : ℝ) ^ (n + 1)) * Real.exp (-(4 * d * (n + 1) : ℝ)) :=
      mul_le_mul_of_nonneg_right hnum (Real.exp_nonneg _)
    _ = _ := by
      rw [show -(4 * d * (n + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) * -(4 * d : ℝ) by push_cast; ring,
        Real.exp_nat_mul]
      dsimp [r]
      rw [mul_pow, mul_assoc]

/-- At every selected sample and start, almost surely all sufficiently fine
grids satisfy the two-step increment bound on a fixed horizon. -/
theorem ae_modulusGridGood
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d))
    (cc : Set (ShellSequence d)) (hcc : Interfaces.Closed.isClosedCubeEvent hd hg P cc)
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (A : ℤ → ℤ → Vec d → Set (ShellSequence d))
    (hA : ∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n →
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z))
    (k : {m : ℤ // m ≠ 0} → ℕ) (hk : ∀ m, isLimitGridGap d c m.1 (k m))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaSel gamma cc (omegaTight cc A) (omegaEx k A))
    (neg : Bool) (L : Vec d → PathLaw d)
    (hL : isSelectedPathLaw hd hg (if neg then Gauge.negateOmegaReg j else j) L)
    (T : ℝ≥0) (x : Vec d) :
    ∀ᵐ w ∂(L x).toMeasure, ∀ᶠ n in atTop,
      let m := modulusNegativeScale n
      w ∈ modulusGridGood T (modulusGridTime gamma c m.1 (k m)).toNNReal ((3 : ℝ) ^ m.1) := by
  obtain ⟨C, hC, hCbound⟩ := SelectionGrid.limitKmStmt_cond d hd c hc hc1
  have hkBound (m : {m : ℤ // m ≠ 0}) := (hCbound P A (fun m n h z hz => ⟨(hA m n h z hz).1, (hA m n h z hz).2.1⟩)
    m.1 m.2 (k m) (hk m)).2.1
  let G (n : ℕ) : Set (ContinuousPath (Vec d)) := let m := modulusNegativeScale n
    modulusGridGood T (modulusGridTime gamma c m.1 (k m)).toNNReal ((3 : ℝ) ^ m.1)
  let K (R : ℕ+) := modulusGridLocalization T (triadicCube d R : Set (Vec d))
  have hLoc : ∀ R : ℕ+, ∀ᵐ w ∂(L x).toMeasure, w ∈ K R → ∀ᶠ n in atTop, w ∈ G n := by
    intro R
    obtain ⟨N, hN⟩ :=
      measure_modulusGridFailure_le hd hg P cc hcc c hc hc1
        A hA k hk j hj neg L hL R
    let bad (n : ℕ) := if N.val ≤ n + 1 then K R \ G n else ∅
    have hs : ∑' n, (L x).toMeasure (bad n) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (gridFailure_summable hd hg hc hC k hkBound T)
        (ENNReal.tsum_le_tsum fun n => ?_)
      by_cases hn : N.val ≤ n + 1
      · rw [show bad n = K R \ G n from ite_eq_left hn]
        exact hN (modulusNegativeScale n) (by dsimp [modulusNegativeScale]; omega) T x
      · simp only [bad, ite_eq_right hn, measure_empty, zero_le]
    filter_upwards [ae_eventually_notMem hs] with w hw hwK
    filter_upwards [hw, eventually_ge_atTop N.val] with n hn hnN
    by_contra hnG
    apply hn
    rw [show bad n = K R \ G n from ite_eq_left (by omega)]
    exact ⟨hwK, hnG⟩
  filter_upwards [eventually_countable_forall.mpr hLoc] with w hw
  obtain ⟨R, hR⟩ := gridLocalization_exhausts T w
  exact hw R hR

end SpontaneousStochasticity.PathModulus
