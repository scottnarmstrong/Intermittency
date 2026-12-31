module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Weighted square sums in the forcing bound

The short interval contributes a factor proportional to the block width.
Below that interval the decay of the forcing weights dominates the growth
of the local energy. Minkowski is applied to the weighted squares.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Block

private theorem blk_forcing_series_terms {β : ℝ} {g N : ℕ} {j k m : ℤ}
    (hβ : 0 ≤ β) (hβ2 : 2 * β ≤ 1) (hβg : β * ((g : ℝ) + 2) ≤ 1)
    (hNr : (N : ℝ) = (k : ℝ) + 2 - j) (hjm : (j : ℝ) ≤ m) (hj : (m : ℝ) - j ≤ (g : ℝ) + 2)
    (a : ℝ≥0∞) (hadef : a = ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 2 : ℝ)))) (w : ℕ → ℝ≥0∞)
    (hwdef : ∀ n : ℕ, w n = ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2) *
      max ((j : ℝ) - ((k : ℝ) + 2 - n)) 0)) *
      ENNReal.ofReal ((3 : ℝ) ^ (β * ((m : ℝ) - min ((k : ℝ) + 2 - n) m))) ^ 2) :
    (∀ n < N, w n ≤ 9) ∧ (∀ n : ℕ, w (n + N) ≤ 9 * a ^ n) := by
  have hw (n : ℕ) :
      w n = ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2) *
        max ((j : ℝ) - ((k : ℝ) + 2 - n)) 0 +
        2 * β * ((m : ℝ) - min ((k : ℝ) + 2 - n) m))) := by
    rw [hwdef]
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_two, ← Real.rpow_mul three_pos.le, ← Real.rpow_add three_pos]
    congr 2
    ring
  constructor
  · intro n hn
    have hn' : (n : ℝ) ≤ N := by exact_mod_cast hn.le
    have hmin : (j : ℝ) ≤ min ((k : ℝ) + 2 - n) m := le_min (by linarith) hjm
    rw [hw, show (9 : ℝ≥0∞) = ENNReal.ofReal ((3 : ℝ) ^ (2 : ℝ)) by norm_num [Real.rpow_two]]
    apply ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hx := mul_le_mul_of_nonneg_left (show (m : ℝ) - min ((k : ℝ) + 2 - n) m ≤
      (g : ℝ) + 2 by linarith) hβ
    have hw0 := le_max_right ((j : ℝ) - ((k : ℝ) + 2 - n)) 0
    linarith
  · intro n
    rw [hw]
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have he : (k : ℝ) + 2 - ((n + N : ℕ) : ℝ) = (j : ℝ) - n := by
      push_cast
      linarith
    rw [he, min_eq_left (by linarith), show (j : ℝ) - ((j : ℝ) - n) = n by ring,
      max_eq_left hn0]
    have hb : -(3 / 2) * (n : ℝ) + 2 * β * ((m : ℝ) - ((j : ℝ) - n)) ≤
        2 + (-(1 / 2 : ℝ)) * n := by
      have h := mul_le_mul_of_nonneg_left hj hβ
      have h' := mul_le_mul_of_nonneg_right hβ2 hn0
      linarith only [h, h', hβg, show
        -(3 / 2) * (n : ℝ) + 2 * β * ((m : ℝ) - ((j : ℝ) - n)) =
          -(3 / 2) * n + 2 * (β * ((m : ℝ) - j)) + (2 * β) * n by ring]
    refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) hb)).trans_eq ?_
    rw [hadef]
    rw [Real.rpow_add three_pos, Real.rpow_mul three_pos.le, Real.rpow_natCast,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), Real.rpow_two]
    norm_num

private theorem blk_sum_head_tail_le (w : ℕ → ℝ≥0∞) (N : ℕ) {a : ℝ≥0∞} {G : ℝ}
    (hG0 : 0 ≤ G) (hG : ENNReal.ofReal G = (1 - a)⁻¹)
    (hhead : ∀ n < N, w n ≤ 9) (htail : ∀ n, w (n + N) ≤ 9 * a ^ n) :
    (∑' n, w n) ≤ ENNReal.ofReal (9 * ((N : ℝ) + G)) := by
  have he : (∑' n, w n) = (∑ n ∈ Finset.range N, w n) + ∑' n, w (n + N) :=
    (ENNReal.summable.sum_add_tsum_nat_add' (f := w) (k := N)).symm
  have hh : (∑ n ∈ Finset.range N, w n) ≤ (N : ℝ≥0∞) * 9 := by
    calc
      _ ≤ ∑ _n ∈ Finset.range N, (9 : ℝ≥0∞) :=
        Finset.sum_le_sum (fun n hn ↦ hhead n (Finset.mem_range.1 hn))
      _ = _ := by simp [nsmul_eq_mul]
  have ht : (∑' n, w (n + N)) ≤ 9 * ENNReal.ofReal G := by
    calc
      _ ≤ ∑' n, 9 * a ^ n := ENNReal.tsum_le_tsum htail
      _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← hG]
  rw [he]
  refine (add_le_add hh ht).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9),
    ENNReal.ofReal_add (Nat.cast_nonneg _) hG0, mul_add]
  simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  rw [mul_comm (N : ℝ≥0∞) 9]

/-- The weighted sum of the squared growth profile in Step 3 has size
at most a constant times one plus the block width. -/
theorem blk_exists_forcing_series_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (g : ℕ), 0 ≤ β → 2 * β ≤ 1 →
      β * ((g : ℝ) + 2) ≤ 1 →
      ∀ (i k m L : ℤ), m - L = g → L - 1 ≤ i → i ≤ m → L < k → k ≤ m →
      (∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2) *
          max (((min k i : ℤ) : ℝ) - ((k : ℝ) + 2 - n)) 0)) *
        ENNReal.ofReal ((3 : ℝ) ^ (β * ((m : ℝ) - min ((k : ℝ) + 2 - n) m))) ^ 2)
        ≤ ENNReal.ofReal (C * (1 + (g : ℝ))) := by
  let a := ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 2 : ℝ)))
  have ha : a < 1 := ENNReal.ofReal_lt_one.2
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  let G := ((1 - a)⁻¹).toReal
  have hGtop : (1 - a)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt ha).ne'
  have hG : ENNReal.ofReal G = (1 - a)⁻¹ := ENNReal.ofReal_toReal hGtop
  let C := 9 * (4 + G)
  have hG0 : 0 ≤ G := ENNReal.toReal_nonneg
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro β g hβ hβ2 hβg i k m L hmk hiL him hkL hkm
  let j := min k i
  let N := (k + 2 - j).toNat
  have hN : (N : ℤ) = k + 2 - j := Int.toNat_of_nonneg (by dsimp only [j]; omega)
  have hNr : (N : ℝ) = (k : ℝ) + 2 - j := by exact_mod_cast hN
  have hj : (m : ℝ) - j ≤ (g : ℝ) + 2 := by
    have h : m - j ≤ (g : ℤ) + 2 := by dsimp only [j]; omega
    exact_mod_cast h
  have hjm : (j : ℝ) ≤ m := by
    exact_mod_cast (show j ≤ m from (min_le_left _ _).trans hkm)
  have hNg : (N : ℝ) ≤ (g : ℝ) + 3 := by
    rw [hNr]
    linarith [show (k : ℝ) ≤ m by exact_mod_cast hkm,
      show (m : ℝ) - j ≤ (g : ℝ) + 1 by
        have h : m - j ≤ (g : ℤ) + 1 := by dsimp only [j]; omega
        exact_mod_cast h]
  let w (n : ℕ) := ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2) *
      max ((j : ℝ) - ((k : ℝ) + 2 - n)) 0)) *
    ENNReal.ofReal ((3 : ℝ) ^ (β * ((m : ℝ) - min ((k : ℝ) + 2 - n) m))) ^ 2
  obtain ⟨hhead, htail⟩ := blk_forcing_series_terms hβ hβ2 hβg hNr hjm hj a rfl w (fun _ ↦ rfl)
  change (∑' n, w n) ≤ _
  refine (blk_sum_head_tail_le w N hG0 hG hhead htail).trans (ENNReal.ofReal_le_ofReal ?_)
  dsimp only [C]
  nlinarith only [hNg, Nat.cast_nonneg (α := ℝ) g,
    mul_nonneg hG0 (Nat.cast_nonneg (α := ℝ) g)]

private theorem blk_eLpNorm_power_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ≥0∞} (hf : Measurable f) {r : ℝ} (hr : 0 < r) :
    eLpNorm f (ENNReal.ofReal r) μ = (∫⁻ ω, f ω ^ r ∂μ) ^ (1 / r) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.2 hr)
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le]
  simp only [enorm_eq_self]

private theorem blk_eLpNorm_tsum_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : ℝ} (hr : 1 ≤ r) {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    eLpNorm (fun ω ↦ ∑' i, f i ω) (ENNReal.ofReal r) μ ≤
      ∑' i, eLpNorm (f i) (ENNReal.ofReal r) μ := by
  have hr0 := zero_lt_one.trans_le hr
  let S (s : Finset ℕ) (ω : Ω) : ℝ≥0∞ := ∑ i ∈ s, f i ω
  have hS (s : Finset ℕ) : Measurable (S s) := s.measurable_fun_sum fun i _ ↦ hf i
  have hm : Monotone fun s : Finset ℕ ↦ fun ω ↦ S s ω ^ r :=
    fun s t h ω ↦ ENNReal.rpow_le_rpow (Finset.sum_mono_set_of_nonneg (fun _ ↦ zero_le) h) hr0.le
  rw [blk_eLpNorm_power_mean (Measurable.tsum hf) hr0]
  have hpow (ω : Ω) : (∑' i, f i ω) ^ r = ⨆ s, S s ω ^ r := by
    rw [ENNReal.tsum_eq_iSup_sum, ← ENNReal.orderIsoRpow_apply r hr0,
      (ENNReal.orderIsoRpow r hr0).map_iSup]
    simp only [ENNReal.orderIsoRpow_apply, S]
  simp_rw [hpow]
  rw [lintegral_iSup_directed_of_measurable (μ := μ) (fun s ↦ (hS s).pow_const _) hm.directed_le,
    ← ENNReal.orderIsoRpow_apply (1 / r) (one_div_pos.mpr hr0),
    (ENNReal.orderIsoRpow (1 / r) (one_div_pos.mpr hr0)).map_iSup, ENNReal.tsum_eq_iSup_sum]
  simp only [ENNReal.orderIsoRpow_apply]
  refine iSup_le fun s ↦ le_iSup_of_le s ?_
  rw [← blk_eLpNorm_power_mean (hS s) hr0, show S s = ∑ i ∈ s, f i from
    funext fun ω ↦ (Finset.sum_apply ω s f).symm]
  exact eLpNorm_sum_le (ENNReal.one_le_ofReal.2 hr)

/-- A finite bound on the weighted sum of squared moments controls the
moment of the weighted square function, whose extended-valued form is
almost surely finite. -/
theorem blk_weighted_rms_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ} (hq : 2 ≤ q) (w : ℕ → ℝ≥0∞) (F : ℕ → Ω → ℝ) (hF : ∀ n, Measurable (F n))
    (hF0 : ∀ n ω, 0 ≤ F n ω) (B : ℕ → ℝ)
    (hB : ∀ n, eLpNorm (F n) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (B n)) :
    let S := fun ω ↦ (∑' n, w n * ENNReal.ofReal (F n ω ^ 2)) ^ (1 / 2 : ℝ)
    eLpNorm S (ENNReal.ofReal q) μ ≤ (∑' n, w n * ENNReal.ofReal (B n) ^ 2) ^ (1 / 2 : ℝ) := by
  intro S
  let X := fun n ω ↦ w n * ENNReal.ofReal (F n ω ^ 2)
  have hXm (n : ℕ) : Measurable (X n) := ((hF n).pow_const 2).ennreal_ofReal.const_mul _
  have hq2 : 1 ≤ q / 2 := by linarith
  have hx (n : ℕ) : eLpNorm (X n) (ENNReal.ofReal (q / 2)) μ ≤ w n * ENNReal.ofReal (B n) ^ 2 := by
    have hr : 0 < q / 2 := by linarith
    have hF2m := ((hF n).pow_const 2).ennreal_ofReal
    have hXeq : eLpNorm (X n) (ENNReal.ofReal (q / 2)) μ =
        w n * eLpNorm (fun ω ↦ ENNReal.ofReal (F n ω ^ 2)) (ENNReal.ofReal (q / 2)) μ := by
      rw [blk_eLpNorm_power_mean (hXm n) hr, blk_eLpNorm_power_mean hF2m hr]
      simp_rw [X, ENNReal.mul_rpow_of_nonneg _ _ hr.le]
      rw [lintegral_const_mul _ (hF2m.pow_const _),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hr.ne', ENNReal.rpow_one]
    rw [hXeq]
    have hm : ENNReal.ofReal (q / 2) * ENNReal.ofReal 2 = ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ q / 2)]
      ring_nf
    have ht := eLpNorm_enorm_rpow (p := ENNReal.ofReal (q / 2)) (μ := μ) (F n)
      (hF n).aestronglyMeasurable (by norm_num : (0 : ℝ) < 2)
    simp only [Real.enorm_of_nonneg (hF0 n _), hm, ENNReal.rpow_two] at ht
    simp_rw [ENNReal.ofReal_pow (hF0 n _)]
    rw [ht]
    exact mul_le_mul' le_rfl (pow_le_pow_left' (hB n) 2)
  have hsum := (blk_eLpNorm_tsum_le hq2 hXm).trans (ENNReal.tsum_le_tsum hx)
  change eLpNorm (fun ω ↦ (∑' n, X n ω) ^ (1 / 2 : ℝ)) (ENNReal.ofReal q) μ ≤ _
  have hm : ENNReal.ofReal q * ENNReal.ofReal (1 / 2) = ENNReal.ofReal (q / 2) := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ q)]
    ring_nf
  have he := eLpNorm_enorm_rpow (p := ENNReal.ofReal q) (μ := μ) (fun ω ↦ ∑' n, X n ω)
    (Measurable.tsum hXm).aestronglyMeasurable (by norm_num : (0 : ℝ) < 1 / 2)
  simp only [enorm_eq_self, hm] at he
  rw [he]
  exact ENNReal.rpow_le_rpow hsum (by norm_num)

end AnomalousScaling.Block
