module

public import AnomalousScaling.TwoLevel.Defs.Box
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import AnomalousScaling.TwoLevel.ChainB.Geometry
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Mathlib.Data.Int.Log
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# `(e.two.gagliardo)`

AZ `sections/09-two-levels.tex:188-192`. The fractional integral over a box of scale `i` is
bounded by the oscillations on the boxes `V_{i'}(x) = (x + □_{i'}) ∩ V`, `i' ≤ i`, about any
constants, and the averages over `x ∈ V` of integrals over `V_{i'}(x)` are bounded by Fubini.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg vecNorm_sq_eq_vecNormSq)
open Algsuperdiff.Frozen.Assumptions.ShellField (norm_vec_le_vecNorm)
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- `V_{i'}(x) = (x + □_{i'}) ∩ V` is a box of scale `i'` (`09:188`). -/
theorem chain_isBox_cube_inter_box {V : Set (Vec d)} {i i' : ℤ} (hV : IsBox V i) (hi : i' ≤ i)
    {x : Vec d} (hx : x ∈ V) : IsBox (cube x i' ∩ V) i' := by
  obtain ⟨a, b, rfl, hab⟩ := hV
  refine ⟨fun n ↦ max (x n - (3 : ℝ) ^ i' / 2) (a n), fun n ↦ min (x n + (3 : ℝ) ^ i' / 2) (b n),
    ?_, fun n ↦ ?_⟩
  · rw [chain_cube_eq_pi, ← Set.pi_inter_distrib]
    simp only [Set.Ioo_inter_Ioo]
  have h3 : (0 : ℝ) < (3 : ℝ) ^ i' := zpow_pos three_pos _
  have hxn := hx n (Set.mem_univ n)
  have hlen : (3 : ℝ) ^ i' / 4 ≤ b n - a n := by
    have h : (3 : ℝ) ^ i' ≤ (3 : ℝ) ^ i := zpow_le_zpow_right₀ (by norm_num) hi
    linarith only [h, (hab n).1]
  constructor
  · rw [le_sub_iff_add_le]
    refine le_min ?_ ?_ <;> rw [← le_sub_iff_add_le'] <;> refine max_le ?_ ?_ <;>
      linarith only [hxn.1, hxn.2, h3, hlen]
  · refine (sub_le_sub (min_le_left _ _) (le_max_left _ _)).trans_eq ?_
    ring

private theorem chain_lintegral_comp_affine {r : ℝ} (hr : r ≠ 0) (t : Vec d) {H : Vec d → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ w, H (t + r • w) = ENNReal.ofReal |(r ^ d)⁻¹| * ∫⁻ w, H w := by
  have h := lintegral_map (μ := (volume : Measure (Vec d))) (f := fun w ↦ H (t + w))
    (g := fun w : Vec d ↦ r • w) (hH.comp (measurable_const_add t)) (measurable_const_smul r)
  rw [Measure.map_addHaar_smul volume hr, lintegral_smul_measure, Module.finrank_fin_fun,
    lintegral_add_left_eq_self H t] at h
  exact h.symm

private theorem chain_vecNormSq_sub_le (u v c : Vec d) :
    vecNormSq (u - v) ≤ 2 * (vecNormSq (u - c) + vecNormSq (v - c)) := by
  simp only [vecNormSq, vecDot, Pi.sub_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  nlinarith only [sq_nonneg (u n + v n - 2 * c n)]

theorem chain_continuous_vecNormSq : Continuous (vecNormSq : Vec d → ℝ) := by
  unfold vecNormSq vecDot
  fun_prop

/-- The change of variables `(x₁, x₂) = (t + w/2, t - w/2)`. -/
private theorem chain_lintegral_midpoint {F : Vec d → Vec d → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ x, ∫⁻ y, F x y = ∫⁻ t, ∫⁻ w, F (t + (1 / 2 : ℝ) • w) (t + (-(1 / 2) : ℝ) • w) := by
  have e1 : ∀ x, ∫⁻ y, F x y = ∫⁻ w, F x (x - w) := fun x ↦
    (lintegral_sub_left_eq_self (F x) x).symm
  have hm1 : Measurable (Function.uncurry fun x w : Vec d ↦ F x (x - w)) :=
    hF.comp (measurable_fst.prodMk (measurable_fst.sub measurable_snd))
  have hm2 : Measurable (Function.uncurry fun w t : Vec d ↦
      F (t + (1 / 2 : ℝ) • w) (t + (-(1 / 2) : ℝ) • w)) :=
    hF.comp ((measurable_snd.add (measurable_fst.const_smul (1 / 2 : ℝ))).prodMk
      (measurable_snd.add (measurable_fst.const_smul (-(1 / 2) : ℝ))))
  rw [lintegral_congr e1, lintegral_lintegral_swap hm1.aemeasurable,
    ← lintegral_lintegral_swap hm2.aemeasurable]
  refine lintegral_congr fun w ↦ ?_
  rw [← lintegral_add_right_eq_self (fun x ↦ F x (x - w)) ((1 / 2 : ℝ) • w)]
  refine lintegral_congr fun t ↦ congrArg _ ?_
  module

/-- The inner integral at the midpoint `t`: `F` vanishes unless `t ± w/2` lie in `B`, and then it
is at most `2 (H(t + w/2) + H(t - w/2))`. -/
private theorem chain_lintegral_pair_le {F : Vec d → Vec d → ℝ≥0∞} {H : Vec d → ℝ≥0∞}
    (hH : Measurable H) (t : Vec d)
    (hF : ∀ w, F (t + (1 / 2 : ℝ) • w) (t + (-(1 / 2) : ℝ) • w) ≤
      2 * (H (t + (1 / 2 : ℝ) • w) + H (t + (-(1 / 2) : ℝ) • w))) :
    ∫⁻ w, F (t + (1 / 2 : ℝ) • w) (t + (-(1 / 2) : ℝ) • w) ≤ 2 ^ (d + 2) * ∫⁻ w, H w := by
  have hint : ∀ r : ℝ, |r| = 1 / 2 → ∫⁻ w, H (t + r • w) = 2 ^ d * ∫⁻ w, H w := fun r hr ↦ by
    have hr0 : r ≠ 0 := fun h ↦ by
      rw [h, abs_zero] at hr
      norm_num at hr
    rw [chain_lintegral_comp_affine hr0 t hH, abs_inv, abs_pow, hr, one_div, inv_pow, inv_inv,
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  have hHr : Measurable fun w : Vec d ↦ H (t + (1 / 2 : ℝ) • w) :=
    hH.comp ((measurable_const_smul _).const_add t)
  refine (lintegral_mono hF).trans (le_of_eq ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left hHr,
    hint _ (abs_of_pos (by norm_num)),
    hint _ (by rw [abs_neg]; exact abs_of_pos (by norm_num)), pow_add]
  ring

/-- The part of the fractional integral at distances in `[3^{l-1}, 3^l)`. -/
private theorem chain_gagliardo_shell (a b : Vec d) (l : ℤ) {G : Vec d → Vec d}
    (hG : Measurable G) {p : ℝ} (hp : 0 ≤ p) (H : Vec d → ℝ≥0∞)
    (hh : ∀ x ∈ Set.univ.pi (fun n ↦ Set.Ioo (a n) (b n)), ∃ c : Vec d,
      ∫⁻ w in cube x l ∩ Set.univ.pi (fun n ↦ Set.Ioo (a n) (b n)),
          ENNReal.ofReal (vecNormSq (G w - c)) ≤ ENNReal.ofReal (((3 : ℝ) ^ l) ^ d) * H x) :
    ∫⁻ x in Set.univ.pi (fun n ↦ Set.Ioo (a n) (b n)),
        ∫⁻ y in Set.univ.pi (fun n ↦ Set.Ioo (a n) (b n)),
          {w : Vec d | (3 : ℝ) ^ (l - 1) ≤ ‖w‖ ∧ ‖w‖ < (3 : ℝ) ^ l}.indicator 1 (x - y) *
            (ENNReal.ofReal (vecNormSq (G x - G y)) *
              ENNReal.ofReal (vecNorm (x - y)) ^ (-p)) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (l - 1)) ^ (-p) *
        (2 ^ (d + 2) * ENNReal.ofReal (((3 : ℝ) ^ l) ^ d)) *
        ∫⁻ x in Set.univ.pi (fun n ↦ Set.Ioo (a n) (b n)), H x := by
  generalize hV : (Set.univ.pi fun n ↦ Set.Ioo (a n) (b n)) = V at hh ⊢
  have hVm : MeasurableSet V := hV ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hconv : ∀ t w : Vec d, t + (1 / 2 : ℝ) • w ∈ V → t + (-(1 / 2) : ℝ) • w ∈ V → t ∈ V := by
    subst hV
    intro t w h1 h2 m _
    have e1 := h1 m (Set.mem_univ m)
    have e2 := h2 m (Set.mem_univ m)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Ioo] at e1 e2
    constructor <;> linarith only [e1.1, e1.2, e2.1, e2.2]
  have h31 : (0 : ℝ) < (3 : ℝ) ^ (l - 1) := zpow_pos three_pos _
  have hD : Measurable fun q : Vec d × Vec d ↦ ENNReal.ofReal (vecNormSq (G q.1 - G q.2)) :=
    (chain_continuous_vecNormSq.measurable.comp
      ((hG.comp measurable_fst).sub (hG.comp measurable_snd))).ennreal_ofReal
  have hNm : MeasurableSet {w : Vec d | ‖w‖ < (3 : ℝ) ^ l} :=
    measurableSet_lt measurable_norm measurable_const
  obtain ⟨F, hF⟩ : ∃ F : Vec d → Vec d → ℝ≥0∞, F = fun x y ↦
      V.indicator 1 x * V.indicator 1 y * {w : Vec d | ‖w‖ < (3 : ℝ) ^ l}.indicator 1 (x - y) *
        ENNReal.ofReal (vecNormSq (G x - G y)) := ⟨_, rfl⟩
  have hFm : Measurable (Function.uncurry F) := by
    subst hF
    exact ((((measurable_const.indicator hVm).comp measurable_fst).mul
      ((measurable_const.indicator hVm).comp measurable_snd)).mul
      ((measurable_const.indicator hNm).comp (measurable_fst.sub measurable_snd))).mul hD
  have hF0 : ∀ x y, F x y ≠ 0 → x ∈ V ∧ y ∈ V ∧ ‖x - y‖ < (3 : ℝ) ^ l ∧
      F x y = ENNReal.ofReal (vecNormSq (G x - G y)) := fun x y h ↦ by
    rw [hF] at h ⊢
    dsimp only at h ⊢
    have hx : x ∈ V := Set.mem_of_indicator_ne_zero
      (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h)))
    have hy : y ∈ V := Set.mem_of_indicator_ne_zero
      (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h)))
    have hxy : x - y ∈ {w : Vec d | ‖w‖ < (3 : ℝ) ^ l} :=
      Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul h))
    refine ⟨hx, hy, hxy, ?_⟩
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Set.indicator_of_mem hxy]
    simp only [Pi.one_apply, one_mul]
  have hκtop : ENNReal.ofReal ((3 : ℝ) ^ (l - 1)) ^ (-p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.2 h31).ne' ENNReal.ofReal_ne_top
  have h1 : ∫⁻ x in V, ∫⁻ y in V,
        {w : Vec d | (3 : ℝ) ^ (l - 1) ≤ ‖w‖ ∧ ‖w‖ < (3 : ℝ) ^ l}.indicator 1 (x - y) *
          (ENNReal.ofReal (vecNormSq (G x - G y)) * ENNReal.ofReal (vecNorm (x - y)) ^ (-p)) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (l - 1)) ^ (-p) * ∫⁻ x, ∫⁻ y, F x y := by
    rw [← lintegral_const_mul' _ _ hκtop, ← lintegral_indicator hVm]
    refine lintegral_mono fun x ↦ ?_
    rw [← lintegral_const_mul' _ _ hκtop]
    by_cases hx : x ∈ V
    swap
    · rw [Set.indicator_of_notMem hx]
      exact zero_le
    rw [Set.indicator_of_mem hx, ← lintegral_indicator hVm]
    refine lintegral_mono fun y ↦ ?_
    by_cases hy : y ∈ V
    swap
    · rw [Set.indicator_of_notMem hy]
      exact zero_le
    rw [Set.indicator_of_mem hy]
    by_cases hxy : x - y ∈ {w : Vec d | (3 : ℝ) ^ (l - 1) ≤ ‖w‖ ∧ ‖w‖ < (3 : ℝ) ^ l}
    swap
    · rw [Set.indicator_of_notMem hxy, zero_mul]
      exact zero_le
    have hFxy : F x y = ENNReal.ofReal (vecNormSq (G x - G y)) := by
      have hN : x - y ∈ {w : Vec d | ‖w‖ < (3 : ℝ) ^ l} := hxy.2
      rw [hF]
      dsimp only
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Set.indicator_of_mem hN]
      simp only [Pi.one_apply, one_mul]
    rw [Set.indicator_of_mem hxy, Pi.one_apply, one_mul, hFxy,
      mul_comm (ENNReal.ofReal ((3 : ℝ) ^ (l - 1)) ^ (-p))]
    refine mul_le_mul' le_rfl ?_
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal (hxy.1.trans (norm_vec_le_vecNorm _))) hp)
  have h3 : ∀ t, ∫⁻ w, F (t + (1 / 2 : ℝ) • w) (t + (-(1 / 2) : ℝ) • w) ≤
      V.indicator (fun t ↦ 2 ^ (d + 2) * ENNReal.ofReal (((3 : ℝ) ^ l) ^ d) * H t) t := by
    intro t
    by_cases ht : t ∈ V
    swap
    · rw [Set.indicator_of_notMem ht]
      refine (lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun w ↦ ?_)).le
      by_contra hw
      obtain ⟨h1, h2, -⟩ := hF0 _ _ hw
      exact ht (hconv t w h1 h2)
    rw [Set.indicator_of_mem ht]
    obtain ⟨c, hc⟩ := hh t ht
    have hBm : MeasurableSet (cube t l ∩ V) := (isBox_cube t l).measurableSet.inter hVm
    have hDm : Measurable fun w ↦ ENNReal.ofReal (vecNormSq (G w - c)) :=
      (chain_continuous_vecNormSq.measurable.comp (hG.sub_const c)).ennreal_ofReal
    refine (chain_lintegral_pair_le (F := F)
      (H := (cube t l ∩ V).indicator fun w ↦ ENNReal.ofReal (vecNormSq (G w - c)))
      (hDm.indicator hBm) t fun w ↦ ?_).trans ?_
    swap
    · rw [lintegral_indicator hBm, mul_assoc]
      exact mul_le_mul' le_rfl hc
    by_cases hw : F (t + (1 / 2 : ℝ) • w) (t + (-(1 / 2) : ℝ) • w) = 0
    · rw [hw]
      exact zero_le
    obtain ⟨hm1, hm2, hmN, hFw⟩ := hF0 _ _ hw
    have hwn : ‖w‖ < (3 : ℝ) ^ l := by
      have e : (t + (1 / 2 : ℝ) • w) - (t + (-(1 / 2) : ℝ) • w) = w := by module
      rwa [e] at hmN
    have hin : ∀ r : ℝ, |r| = 1 / 2 → t + r • w ∈ cube t l := fun r hr ↦
      chain_mem_cube.2 fun m ↦ by
        have hm : |w m| < (3 : ℝ) ^ l := lt_of_le_of_lt (norm_le_pi_norm w m) hwn
        rw [Pi.add_apply, Pi.smul_apply, add_sub_cancel_left, smul_eq_mul, abs_mul, hr]
        linarith only [hm]
    have hB1 : t + (1 / 2 : ℝ) • w ∈ cube t l ∩ V := ⟨hin _ (abs_of_pos (by norm_num)), hm1⟩
    have hB2 : t + (-(1 / 2) : ℝ) • w ∈ cube t l ∩ V :=
      ⟨hin _ (by rw [abs_neg]; exact abs_of_pos (by norm_num)), hm2⟩
    rw [hFw, Set.indicator_of_mem hB1, Set.indicator_of_mem hB2,
      ← ENNReal.ofReal_add (vecNormSq_nonneg _) (vecNormSq_nonneg _),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal (chain_vecNormSq_sub_le _ _ _)
  have hΛtop : (2 : ℝ≥0∞) ^ (d + 2) * ENNReal.ofReal (((3 : ℝ) ^ l) ^ d) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) ENNReal.ofReal_ne_top
  refine h1.trans ?_
  rw [chain_lintegral_midpoint hFm, mul_assoc]
  refine mul_le_mul' le_rfl ((lintegral_mono h3).trans (le_of_eq ?_))
  rw [lintegral_indicator hVm, lintegral_const_mul' _ _ hΛtop]

private theorem chain_gagliardo_const (d : ℕ) (s : ℝ) (l : ℤ) :
    ENNReal.ofReal ((3 : ℝ) ^ (l - 1)) ^ (-((d : ℝ) + 2 * s)) *
        (2 ^ (d + 2) * ENNReal.ofReal (((3 : ℝ) ^ l) ^ d)) =
      ENNReal.ofReal (2 ^ (d + 2) * (3 : ℝ) ^ ((d : ℝ) + 2 * s) *
        (3 : ℝ) ^ (-(2 * s) * (l : ℝ))) := by
  have h31 : (0 : ℝ) < (3 : ℝ) ^ (l - 1) := zpow_pos three_pos _
  rw [ENNReal.ofReal_rpow_of_pos h31, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_pow zero_le_two, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg h31.le _)]
  congr 1
  have e1 : ((3 : ℝ) ^ (l - 1)) ^ (-((d : ℝ) + 2 * s)) =
      (3 : ℝ) ^ (((l : ℝ) - 1) * -((d : ℝ) + 2 * s)) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul zero_le_three]
    push_cast
    rfl
  have e2 : ((3 : ℝ) ^ l) ^ d = (3 : ℝ) ^ ((l : ℝ) * d) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul_natCast zero_le_three]
  have e3 : (3 : ℝ) ^ (((l : ℝ) - 1) * -((d : ℝ) + 2 * s)) * (3 : ℝ) ^ ((l : ℝ) * d) =
      (3 : ℝ) ^ ((d : ℝ) + 2 * s) * (3 : ℝ) ^ (-(2 * s) * (l : ℝ)) := by
    rw [← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
    congr 1
    ring
  rw [e1, e2]
  linear_combination (2 : ℝ) ^ (d + 2) * e3

/-- **`(e.two.gagliardo)`** (`09:189-191`), for a product of intervals of lengths at most `3^i`:
the constants `c` about which the oscillation on `(x + □_{i'}) ∩ V` is measured are free. -/
theorem chain_gagliardo (a b : Vec d) (i : ℤ) (hab : ∀ n, b n - a n ≤ (3 : ℝ) ^ i)
    {G : Vec d → Vec d} (hG : Measurable G) {s : ℝ} (hs : 0 ≤ s) (h : ℤ → Vec d → ℝ≥0∞)
    (hh : ∀ n : ℕ, ∀ x ∈ Set.univ.pi (fun n ↦ Set.Ioo (a n) (b n)), ∃ c : Vec d,
      ∫⁻ w in cube x (i - n) ∩ Set.univ.pi (fun n ↦ Set.Ioo (a n) (b n)),
          ENNReal.ofReal (vecNormSq (G w - c)) ≤
        ENNReal.ofReal (((3 : ℝ) ^ (i - n)) ^ d) * h (i - n) x) :
    ∫⁻ x in Set.univ.pi (fun n ↦ Set.Ioo (a n) (b n)),
        ∫⁻ y in Set.univ.pi (fun n ↦ Set.Ioo (a n) (b n)),
          ENNReal.ofReal (vecNormSq (G x - G y)) *
            ENNReal.ofReal (vecNorm (x - y)) ^ (-((d : ℝ) + 2 * s)) ≤
      ∑' n : ℕ, ENNReal.ofReal (2 ^ (d + 2) * (3 : ℝ) ^ ((d : ℝ) + 2 * s) *
          (3 : ℝ) ^ (-(2 * s) * ((i - n : ℤ) : ℝ))) *
        ∫⁻ x in Set.univ.pi (fun n ↦ Set.Ioo (a n) (b n)), h (i - n) x := by
  have hshell := fun n : ℕ ↦ chain_gagliardo_shell a b (i - n) hG
    (p := (d : ℝ) + 2 * s) (add_nonneg (Nat.cast_nonneg d) (mul_nonneg zero_le_two hs))
    (h (i - n)) (hh n)
  simp only [chain_gagliardo_const] at hshell
  refine le_trans ?_ (ENNReal.tsum_le_tsum hshell)
  have hbound : ∀ x ∈ Set.univ.pi (fun n ↦ Set.Ioo (a n) (b n)),
      ∀ y ∈ Set.univ.pi (fun n ↦ Set.Ioo (a n) (b n)), ‖x - y‖ < (3 : ℝ) ^ i := by
    intro x hx y hy
    refine (pi_norm_lt_iff (zpow_pos three_pos _)).2 fun n ↦ ?_
    have h1 := hx n (Set.mem_univ n)
    have h2 := hy n (Set.mem_univ n)
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hab n]
  have hVm : MeasurableSet (Set.univ.pi fun n ↦ Set.Ioo (a n) (b n)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  generalize (Set.univ.pi fun n ↦ Set.Ioo (a n) (b n)) = V at hbound hVm ⊢
  obtain ⟨f, hf⟩ : ∃ f : Vec d → Vec d → ℝ≥0∞, f = fun x y ↦
      ENNReal.ofReal (vecNormSq (G x - G y)) *
        ENNReal.ofReal (vecNorm (x - y)) ^ (-((d : ℝ) + 2 * s)) := ⟨_, rfl⟩
  have hfxy : ∀ x y : Vec d, ENNReal.ofReal (vecNormSq (G x - G y)) *
      ENNReal.ofReal (vecNorm (x - y)) ^ (-((d : ℝ) + 2 * s)) = f x y := fun x y ↦ by rw [hf]
  simp only [hfxy]
  obtain ⟨E, hE⟩ : ∃ E : ℕ → Set (Vec d), E = fun n : ℕ ↦
      {w : Vec d | (3 : ℝ) ^ (i - n - 1) ≤ ‖w‖ ∧ ‖w‖ < (3 : ℝ) ^ (i - n)} := ⟨_, rfl⟩
  have hEw : ∀ n : ℕ,
      {w : Vec d | (3 : ℝ) ^ (i - n - 1) ≤ ‖w‖ ∧ ‖w‖ < (3 : ℝ) ^ (i - n)} = E n := fun n ↦ by
    rw [hE]
  simp only [hEw]
  have hEm : ∀ n, MeasurableSet (E n) := fun n ↦ by
    rw [hE]
    exact (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hfm : Measurable (Function.uncurry f) := by
    have hvn : Measurable fun w : Vec d ↦ vecNorm w := by
      have : Continuous fun w : Vec d ↦ vecNorm w := by
        unfold Homogenization.Book.Ch02.vecNorm
        fun_prop
      exact this.measurable
    rw [hf]
    exact ((chain_continuous_vecNormSq.measurable.comp
      ((hG.comp measurable_fst).sub (hG.comp measurable_snd))).ennreal_ofReal).mul
      ((hvn.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal.pow_const _)
  have hfE : ∀ n, Measurable fun q : Vec d × Vec d ↦
      (E n).indicator 1 (q.1 - q.2) * f q.1 q.2 := fun n ↦
    ((measurable_const.indicator (hEm n)).comp (measurable_fst.sub measurable_snd)).mul hfm
  -- the dyadic decomposition of the distance
  have hpt : ∀ x ∈ V, ∀ y ∈ V, f x y ≤ ∑' n : ℕ, (E n).indicator 1 (x - y) * f x y := by
    intro x hx y hy
    rcases eq_or_ne x y with rfl | hxy
    · have h0 : f x x = 0 := by simp [hf, vecNormSq, vecDot]
      rw [h0]
      exact zero_le
    have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    obtain ⟨l, hl⟩ : ∃ l, l = Int.log 3 ‖x - y‖ := ⟨_, rfl⟩
    have h1 : (3 : ℝ) ^ l ≤ ‖x - y‖ := by
      rw [hl]
      exact_mod_cast Int.zpow_log_le_self (b := 3) (by norm_num) hr
    have h2 : ‖x - y‖ < (3 : ℝ) ^ (l + 1) := by
      rw [hl]
      exact_mod_cast Int.lt_zpow_succ_log_self (b := 3) (by norm_num) ‖x - y‖
    have hli : l < i := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1
      (h1.trans_lt (hbound x hx y hy))
    obtain ⟨n, hn⟩ : ∃ n : ℕ, i - (n : ℤ) = l + 1 := ⟨(i - 1 - l).toNat, by lia⟩
    have hmem : x - y ∈ E n := by
      rw [hE]
      refine ⟨?_, ?_⟩
      · rw [hn, add_sub_cancel_right]
        exact h1
      · rwa [hn]
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum n)
    rw [Set.indicator_of_mem hmem, Pi.one_apply, one_mul]
  have hm : ∀ n, Measurable fun x ↦ ∫⁻ y in V, (E n).indicator 1 (x - y) * f x y := fun n ↦
    Measurable.lintegral_prod_right' (ν := volume.restrict V) (hfE n)
  calc ∫⁻ x in V, ∫⁻ y in V, f x y
      ≤ ∫⁻ x in V, ∫⁻ y in V, ∑' n : ℕ, (E n).indicator 1 (x - y) * f x y :=
        setLIntegral_mono' hVm fun x hx ↦ setLIntegral_mono' hVm fun y hy ↦ hpt x hx y hy
    _ = ∑' n : ℕ, ∫⁻ x in V, ∫⁻ y in V, (E n).indicator 1 (x - y) * f x y := by
        rw [← lintegral_tsum fun n ↦ (hm n).aemeasurable]
        exact lintegral_congr fun x ↦ lintegral_tsum fun n ↦
          ((hfE n).comp measurable_prodMk_left).aemeasurable

/-- `∫_V ∫_{V_i(x)} N ≤ 3^{di} ∫_V N`. -/
theorem chain_lintegral_lintegral_cube_le (V : Set (Vec d)) (i : ℤ) {N : Vec d → ℝ≥0∞}
    (hN : Measurable N) :
    ∫⁻ x in V, ∫⁻ w in cube x i ∩ V, N w ≤
      ENNReal.ofReal (((3 : ℝ) ^ i) ^ d) * ∫⁻ w in V, N w := by
  have e : ∀ x, ∫⁻ w in cube x i ∩ V, N w = ∫⁻ w in V, (cube x i).indicator N w := fun x ↦ by
    rw [setLIntegral_indicator (isBox_cube x i).measurableSet]
  have hm : Measurable (Function.uncurry fun x w : Vec d ↦ (cube x i).indicator N w) := by
    have h : (Function.uncurry fun x w : Vec d ↦ (cube x i).indicator N w) =
        {p : Vec d × Vec d | p.2 ∈ cube p.1 i}.indicator fun p ↦ N p.2 := rfl
    rw [h]
    exact (hN.comp measurable_snd).indicator (chain_measurableSet_cube_pair i)
  rw [lintegral_congr e, lintegral_lintegral_swap hm.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w ↦ ?_
  have hsym : ∀ x, (cube x i).indicator N w = (cube w i).indicator (fun _ ↦ N w) x := fun x ↦ by
    have h : w ∈ cube x i ↔ x ∈ cube w i := by
      simp only [chain_mem_cube, abs_sub_comm]
    by_cases hw : w ∈ cube x i
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (h.1 hw)]
    · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (mt h.2 hw)]
  rw [lintegral_congr hsym, lintegral_indicator_const (isBox_cube w i).measurableSet, mul_comm]
  refine mul_le_mul' ?_ le_rfl
  refine (Measure.restrict_apply_le _ _).trans (le_of_eq ?_)
  rw [← chain_volume_cube w, ENNReal.ofReal_toReal (chain_volume_cube_ne_top _ _)]

end AnomalousScaling.TwoLevel
