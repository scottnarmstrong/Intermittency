module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import IntermittentField.Exponents.Projections.Face
import IntermittentField.Ext.IncLower.Increment
import Mathlib.Topology.Algebra.Order.Floor
import QuenchedIntermittency.Ext.Inc.Upper

/-! # The increments in one direction, from the cells

`sections/11-increments.tex`, proof of Theorem 3.18, "Upper limits". For a fixed function `u`, order `p` and direction
`v`, a lower bound of rate `a` for the averages of `|v · (∇u)_Q|^p` over the cells of `A_*` and an upper bound of the
same rate for those of `|(∇u)_Q|^p` give the lower bound `r ^ (p - a + ε)` for the increments at all small radii: in
*The intermittent field*, Lemma 11.7, the coarse cells are taken `⌊l N⌋` scales above the radius, and the boundary
layer is negligible for small `l`. -/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Increments

/-- Two exponentials of smaller rate are absorbed. -/
private theorem eventually_exp_add_exp_le {b₁ b₂ b : ℝ} (h₁ : b₁ < b) (h₂ : b₂ < b) (A₁ A₂ : ℝ) :
    ∀ᶠ N : ℤ in atTop, A₁ * (3 : ℝ) ^ ((N : ℝ) * b₁) + A₂ * (3 : ℝ) ^ ((N : ℝ) * b₂) ≤ (3 : ℝ) ^ ((N : ℝ) * b) := by
  have ht {c : ℝ} (hc : c < b) : Tendsto (fun N : ℤ ↦ (3 : ℝ) ^ ((N : ℝ) * (c - b))) atTop (𝓝 0) :=
    (tendsto_rpow_atBot_of_base_gt_one 3 (by norm_num)).comp
      (tendsto_intCast_atTop_atTop.atTop_mul_const_of_neg (sub_neg.2 hc))
  have h := ((ht h₁).const_mul A₁).add ((ht h₂).const_mul A₂)
  rw [mul_zero, mul_zero, add_zero] at h
  filter_upwards [h.eventually_le_const zero_lt_one] with N hN
  have h' := mul_le_mul_of_nonneg_right hN (show (0 : ℝ) ≤ 3 ^ ((N : ℝ) * b) by positivity)
  rw [one_mul, add_mul, mul_assoc, mul_assoc, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos] at h'
  simpa only [mul_sub, sub_add_cancel] using h'

/-- The depth of the coarse cells and the error of the rates. -/
private theorem exists_parameters {p a e : ℝ} (hp : 2 ≤ p) (hap : a < p / 2) (he : 0 < e) (hea : e < a) :
    ∃ l η : ℝ, 0 < l ∧ l ≤ 1 / 2 ∧ 0 < η ∧ η < a ∧ a + η < p ∧ (a - e) / p < (1 - l) * ((a - η) / p) ∧
      (a + η) / p - l * (1 - 1 / p) < (1 - l) * ((a - η) / p) := by
  have hp0 : 0 < p := by linarith
  have ha : 0 < a := he.trans hea
  have hg : 0 < p - 1 - a := by linarith
  have hl : 0 < e / (2 * a) := by positivity
  have hla : e / (2 * a) * a = e / 2 := by field_simp
  have hη : 0 < min (e / 4) (e / (2 * a) * (p - 1 - a) / 4) := lt_min (by linarith) (by positivity)
  have h₁ := min_le_left (e / 4) (e / (2 * a) * (p - 1 - a) / 4)
  have h₂ := min_le_right (e / 4) (e / (2 * a) * (p - 1 - a) / 4)
  set η := min (e / 4) (e / (2 * a) * (p - 1 - a) / 4)
  set l := e / (2 * a)
  have hlη : 0 < l * η := mul_pos hl hη
  have hlg : 0 < l * (p - 1 - a) := mul_pos hl hg
  refine ⟨l, η, hl, ?_, hη, by linarith, by linarith, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right (by nlinarith only [hla, h₁, hlη, he]) hp0
  · rw [show (a + η) / p - l * (1 - 1 / p) = (a + η - l * (p - 1)) / p by field_simp, ← mul_div_assoc]
    exact div_lt_div_of_pos_right (by nlinarith only [h₂, hlη, hlg]) hp0

/-- **The increments in one direction, lower bound**, from the averages over the cells of `A_*`. -/
theorem eventually_rpow_le_increment (d : ℕ) (hd : 2 ≤ d) {u : Vec d → ℝ} (hu : ContinuousOn u (closure (cube 0 0)))
    {p a : ℝ} (hp : 2 ≤ p) (ha : 0 < a) (hap : a < p / 2) {v : Vec d} (hv : vecNorm v = 1)
    (hlow : ∀ η : ℝ, 0 < η → ∀ᶠ N : ℤ in atTop, (3 : ℝ) ^ ((N : ℝ) * (a - η)) ≤
      cellAvg (cellIndex d (-N) (-2)) fun y ↦ |vecDot v (cubeFaceGrad (latticePt (-N) y) (-N) u)| ^ p)
    (hup : ∀ η : ℝ, 0 < η → ∀ᶠ N : ℤ in atTop,
      (cellAvg (cellIndex d (-N) (-2)) fun y ↦ vecNorm (cubeFaceGrad (latticePt (-N) y) (-N) u) ^ p) ≤
        (3 : ℝ) ^ ((N : ℝ) * (a + η))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ)) in comap Subtype.val (𝓝[>] (0 : ℝ)),
      r.val ^ (p - a + ε) ≤ volumeAverage (cube 0 (-2)) fun x ↦ |u (x + r.val • v) - u x| ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 / p ≤ 1 := (div_le_one hp0).2 (by linarith)
  have he : 0 < min ε (a / 2) := lt_min hε (half_pos ha)
  have heε : min ε (a / 2) ≤ ε := min_le_left _ _
  have hea : min ε (a / 2) < a := (min_le_right _ _).trans_lt (half_lt_self ha)
  set e := min ε (a / 2)
  obtain ⟨l, η, hl, hl2, hη, hηa, hηp, hL₁, hL₂⟩ := exists_parameters hp hap he hea
  obtain ⟨T, hT, htail⟩ := Inc.qiinc_triadic_tail_le ((div_lt_one hp0).2 hηp)
  obtain ⟨C, hC, H⟩ := faceGrad_le_increment_lib d hd
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 (hlow η hη)
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.1 (hup η hη)
  apply Inc.qiinc_eventually_of_triadic
  filter_upwards [eventually_ge_atTop (max 8 (max (2 * K₁) K₂)),
    (tendsto_floor_atTop.comp (tendsto_intCast_atTop_atTop.const_mul_atTop hl)).eventually_ge_atTop 3,
    eventually_exp_add_exp_le hL₂ hL₁ (C * 9 * T) 3] with N hN hk hbig r hr hr'
  change 3 ≤ ⌊l * (N : ℝ)⌋ at hk
  have hN0 : (0 : ℝ) ≤ N := by exact_mod_cast (show 0 ≤ N by omega)
  have hk₁ := Int.floor_le (l * (N : ℝ))
  have hk₂ := (Int.lt_floor_add_one (l * (N : ℝ))).le
  set k : ℤ := ⌊l * (N : ℝ)⌋
  have hk₃ : 2 * k ≤ N := by
    have : 2 * (k : ℝ) ≤ N := by nlinarith only [hk₁, hl2, hN0]
    exact_mod_cast this
  have hr0 : 0 < r.val := r.2.1
  set I := volumeAverage (cube 0 (-2)) fun x ↦ |u (x + r.val • v) - u x| ^ p with hI
  have hI0 : 0 ≤ I := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  have hnorm : (volumeAverage (cube 0 (-2)) fun x ↦ |(u (x + r.val • v) - u x) / r.val| ^ p) = r.val ^ (-p) * I := by
    simp only [hI, volumeAverage, Real.rpow_neg hr0.le]
    simp_rw [abs_div, abs_of_pos hr0, Real.div_rpow (abs_nonneg _) hr0.le, div_eq_mul_inv, integral_mul_const]
    ring
  have hscale : -N - 1 + k = -(N + 1 - k) := by ring
  have h := H u hu (-N - 1) k hk (by omega) r.val hr (by simpa using hr') v hv p hp
  rw [hnorm, hscale, sub_add_cancel] at h
  -- the fine cells
  have htail' := htail N (fun s ↦ (cellAvg (cellIndex d (-N - (s : ℤ)) (-2)) fun y ↦
    vecNorm (cubeFaceGrad (latticePt (-N - s) y) (-N - s) u) ^ p) ^ (1 / p)) fun s ↦ by
      have hs := hK₂ (N + s) (by omega)
      rw [neg_add, ← sub_eq_add_neg] at hs
      refine (Real.rpow_le_rpow (div_nonneg (finsum_nonneg fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) (by positivity))
        hs (by positivity)).trans_eq ?_
      rw [← Real.rpow_mul (by norm_num)]
      push_cast
      ring_nf
  have hlayer : (3 : ℝ) ^ (-((k : ℝ) - 1) * (1 - 1 / p)) ≤ 9 * (3 : ℝ) ^ (-((N : ℝ) * (l * (1 - 1 / p)))) := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num, ← Real.rpow_add three_pos]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hq : 0 < 1 / p := by positivity
    nlinarith only [hk₂, hp1, hq]
  have h' : ENNReal.ofReal ((3 : ℝ) ^ ((N : ℝ) * ((1 - l) * ((a - η) / p)))) ≤ ENNReal.ofReal ((r.val ^ (-p) * I) ^ (1 / p)) +
      ENNReal.ofReal (C * 9 * T * (3 : ℝ) ^ ((N : ℝ) * ((a + η) / p - l * (1 - 1 / p)))) := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (h.trans (add_le_add le_rfl ?_))
    · refine le_trans ?_ (Real.rpow_le_rpow (by positivity) (hK₁ (N + 1 - k) (by omega)) (by positivity))
      rw [← Real.rpow_mul (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hηa' : 0 < (a - η) / p := div_pos (sub_pos.2 hηa) hp0
      have hj : (1 - l) * (N : ℝ) ≤ ((N + 1 - k : ℤ) : ℝ) := by push_cast; linarith only [hk₁]
      refine le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_right hj hηa'.le).trans_eq (by ring))
    · refine (mul_le_mul' le_rfl ((ENNReal.tsum_le_tsum fun s ↦ ENNReal.ofReal_le_ofReal ?_).trans htail')).trans ?_
      · refine mul_le_mul_of_nonneg_right ?_
          (Real.rpow_nonneg (div_nonneg (finsum_nonneg fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) (by positivity)) _)
        exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg s))
      · rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlayer hC.le)
          (by positivity)).trans_eq ?_)
        rw [show (N : ℝ) * ((a + η) / p - l * (1 - 1 / p)) = -(N * (l * (1 - 1 / p))) + N * ((a + η) / p) by ring,
          Real.rpow_add three_pos]
        ring
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h'
  -- the radius
  have hrad : r.val ^ (-((a - e) / p)) ≤ (r.val ^ (-p) * I) ^ (1 / p) := by
    have h₃ : 3 * (3 : ℝ) ^ ((N : ℝ) * ((a - e) / p)) ≤ (r.val ^ (-p) * I) ^ (1 / p) := by linarith only [h', hbig]
    refine le_trans ?_ h₃
    have he' : 0 ≤ (a - e) / p := div_nonneg (sub_nonneg.2 hea.le) hp0.le
    have he1 : (a - e) / p ≤ 1 := (div_le_one hp0).2 (by linarith)
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hr (neg_nonpos.2 he')).trans ?_
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
    nth_rewrite 2 [← Real.rpow_one 3]
    rw [← Real.rpow_add three_pos]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    linarith only [he1]
  have hrp := Real.rpow_le_rpow (by positivity) hrad hp0.le
  rw [← Real.rpow_mul hr0.le, ← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one, neg_mul,
    div_mul_cancel₀ _ hp0.ne'] at hrp
  have hfin := mul_le_mul_of_nonneg_left hrp (Real.rpow_nonneg hr0.le p)
  rw [← Real.rpow_add hr0, ← mul_assoc, ← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero, one_mul] at hfin
  refine (Real.rpow_le_rpow_of_exponent_ge hr0 (r.2.2.trans (by norm_num)) ?_).trans hfin
  linarith only [heε]

end ScalarMultifractal.Increments
