module

public import IntermittentField.Ext.IncUpper.Increment
public import QuenchedIntermittency.Ext.Inc.Radius
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Pathwise upper moment envelope

Summing the *intermittent field* upper increment inequality on the event of cell moment growth gives
a bound uniform in direction (sections/06-zero.tex:38).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open Filter Set
open scoped ENNReal Topology

namespace QuenchedIntermittency.Inc

/-- The weighted geometric tail used in the upper increment estimate, with the depth dependence
factored outside the sum. -/
theorem qiinc_triadic_tail_le {b : ℝ} (hb : b < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℤ) (f : ℕ → ℝ),
      (∀ s : ℕ, f s ≤ (3 : ℝ) ^ (((N : ℝ) + s) * b)) →
      (∑' s : ℕ, ENNReal.ofReal (((s : ℝ) + 1) * (3 : ℝ) ^ (-(s : ℤ)) * f s)) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ ((N : ℝ) * b)) := by
  let t : ℝ := (3 : ℝ) ^ (b - 1)
  have ht0 : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have ht1 : ‖t‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos ht0]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.2 hb)
  let g (s : ℕ) := ((s : ℝ) + 1) * t ^ s
  have hg (s : ℕ) : 0 ≤ g s := by dsimp [g]; positivity
  have hs : Summable g := by
    simpa only [g, add_mul, one_mul, pow_one] using
      (summable_pow_mul_geometric_of_norm_lt_one 1 ht1).add (summable_geometric_of_norm_lt_one ht1)
  have hsum : 0 ≤ ∑' s, g s := tsum_nonneg hg
  refine ⟨1 + ∑' s, g s, by linarith, fun N f hf ↦ ?_⟩
  let A : ℝ := (3 : ℝ) ^ ((N : ℝ) * b)
  have hA : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  calc
    _ ≤ ∑' s : ℕ, ENNReal.ofReal (g s * A) := by
      refine ENNReal.tsum_le_tsum fun s ↦ ENNReal.ofReal_le_ofReal ?_
      refine (mul_le_mul_of_nonneg_left (hf s) (by positivity)).trans_eq ?_
      dsimp [g, t, A]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_intCast, Int.cast_neg,
        Int.cast_natCast, mul_assoc, ← Real.rpow_add (by norm_num), mul_assoc,
        ← Real.rpow_add (by norm_num)]
      congr 2
      ring
    _ = ENNReal.ofReal ((∑' s, g s) * A) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun s ↦ mul_nonneg (hg s) hA.le) (hs.mul_right A),
        tsum_mul_right]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hA.le)

/-- Eventual upper power bounds for the increment moments, uniformly in the direction.
The exponent a is the upper logarithmic growth rate of the outer cube's face-gradient moments. -/
theorem qiinc_upper_power (d : ℕ) (hd : 2 ≤ d) {u : Vec d → ℝ}
    (hu : ContinuousOn u (closure (cube 0 0))) {p a : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a)
    (hap : a < p / 2)
    (hcell : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℤ in atTop,
      cellAvg (cellIndex d (-N) (-1)) (fun y ↦
        vecNorm (cubeFaceGrad (latticePt (-N) y) (-N) u) ^ p) ≤ (3 : ℝ) ^ ((N : ℝ) * (a + ε))) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ r : Ioc 0 ((3 : ℝ) ^ (-4 : ℤ)) in comap Subtype.val (𝓝[>] (0 : ℝ)),
        ∀ v : Vec d, vecNorm v = 1 →
          volumeAverage (cube 0 (-2)) (fun x ↦ |u (x + r.val • v) - u x| ^ p) ≤
            r.val ^ (p - a - ε) := by
  intro ε hε
  let η := min (ε / 2) ((p / 2 - a) / 2)
  have hη : 0 < η := lt_min (by positivity) (half_pos (sub_pos.2 hap))
  have hηε : η < ε := (min_le_left _ _).trans_lt (by linarith)
  have hηa : a + η < p := by
    have := min_le_right (ε / 2) ((p / 2 - a) / 2)
    linarith
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  let b := (a + η) / p
  have hb : b < 1 := (div_lt_one hp0).2 hηa
  obtain ⟨S, hS, htail⟩ := qiinc_triadic_tail_le hb
  obtain ⟨C, hC, hUpper⟩ := increment_le_faceGrad_lib d hd
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hcell η hη)
  have hpow : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), (C * S) ^ p * r ^ (ε - η) ≤ 1 := by
    have hc : Continuous (fun r : ℝ ↦ (C * S) ^ p * r ^ (ε - η)) :=
      continuous_const.mul (Real.continuous_rpow_const (sub_nonneg.2 hηε.le))
    have ht : Tendsto (fun r : ℝ ↦ (C * S) ^ p * r ^ (ε - η)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.zero_rpow (sub_pos.2 hηε).ne', mul_zero] using hc.tendsto 0
    exact eventually_nhdsWithin_of_eventually_nhds ((ht.eventually (gt_mem_nhds zero_lt_one)).mono
      fun _ hh ↦ hh.le)
  have hshell : ∀ᶠ N : ℤ in atTop, ∀ r : Ioc 0 ((3 : ℝ) ^ (-4 : ℤ)),
      (3 : ℝ) ^ (-N - 1) ≤ r.val → r.val < (3 : ℝ) ^ (-N) →
      ∀ v : Vec d, vecNorm v = 1 →
        volumeAverage (cube 0 (-2)) (fun x ↦ |u (x + r.val • v) - u x| ^ p) ≤
          (C * S) ^ p * r.val ^ (p - a - η) := by
    filter_upwards [eventually_ge_atTop (max 4 K)] with N hN r hr hr' v hv
    let f (s : ℕ) := (cellAvg (cellIndex d (-N - s) (-1)) (fun y ↦
      vecNorm (cubeFaceGrad (latticePt (-N - s) y) (-N - s) u) ^ p)) ^ (1 / p)
    have hf (s : ℕ) : f s ≤ (3 : ℝ) ^ (((N : ℝ) + s) * b) := by
      have hs := hK (N + s) (by omega)
      rw [neg_add, ← sub_eq_add_neg, Int.cast_add, Int.cast_natCast] at hs
      have hnn : 0 ≤ cellAvg (cellIndex d (-N - s) (-1)) (fun y ↦
          vecNorm (cubeFaceGrad (latticePt (-N - s) y) (-N - s) u) ^ p) :=
        div_nonneg (finsum_nonneg fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) (by positivity)
      apply (Real.rpow_le_rpow hnn hs (by positivity : 0 ≤ 1 / p)).trans_eq
      rw [← Real.rpow_mul (by norm_num)]
      congr 1
      unfold b
      ring
    let I := volumeAverage (cube 0 (-2)) (fun x ↦ |u (x + r.val • v) - u x| ^ p)
    have hI : 0 ≤ I := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
    have hr0 := r.property.1
    have hB := (hUpper u hu N ((le_max_left _ _).trans hN) r.val hr hr' v hv p hp).trans
      (mul_le_mul' le_rfl (htail N f hf))
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hB
    have hB' := Real.rpow_le_rpow (Real.rpow_nonneg hI _) hB hp0.le
    rw [← Real.rpow_mul hI, one_div_mul_cancel hp0.ne', Real.rpow_one] at hB'
    have hcomp : (3 : ℝ) ^ ((N : ℝ) * b * p) ≤ r.val ^ (-(a + η)) := by
      have h := Real.rpow_le_rpow_of_nonpos hr0 hr'.le (show -(a + η) ≤ 0 by linarith)
      rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), Int.cast_neg] at h
      convert h using 2
      unfold b
      field_simp
    refine hB'.trans ?_
    rw [show C * r.val * (S * (3 : ℝ) ^ ((N : ℝ) * b)) =
        (C * S) * (r.val * (3 : ℝ) ^ ((N : ℝ) * b)) by ring,
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hr0.le (by positivity),
      ← Real.rpow_mul (by norm_num), show p - a - η = p + -(a + η) by ring,
      Real.rpow_add hr0]
    gcongr
  filter_upwards [hpow.comap (Subtype.val : Ioc 0 ((3 : ℝ) ^ (-4 : ℤ)) → ℝ),
    qiinc_eventually_of_triadic hshell] with r hr hU v hv
  refine (hU v hv).trans ?_
  calc
    _ = ((C * S) ^ p * r.val ^ (ε - η)) * r.val ^ (p - a - ε) := by
      rw [mul_assoc, ← Real.rpow_add r.property.1]
      congr 2
      ring
    _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg r.property.1.le _) hr

/-- Eventual upper power envelopes give a lower logarithmic slope as the radius decreases to
zero. Zero moments have slope positive infinity under the extended logarithm convention. -/
theorem qiinc_liminf_of_upper_power
    {I : Ioc 0 ((3 : ℝ) ^ (-4 : ℤ)) → ℝ≥0∞} {a : ℝ}
    (h : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ r in comap Subtype.val (𝓝[>] (0 : ℝ)), I r ≤ ENNReal.ofReal (r.val ^ (a - ε))) :
    (a : EReal) ≤ liminf (fun r ↦ ENNReal.log (I r) * ((Real.log r.val)⁻¹ : ℝ))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) := by
  by_contra! hlt
  obtain ⟨b, hb, hba⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  have hba' : b < a := EReal.coe_lt_coe_iff.1 hba
  have he := (h (a - b) (sub_pos.2 hba')).mono fun r hr ↦ by
    have hr1 : r.val < 1 := r.property.2.trans_lt (by norm_num)
    rw [sub_sub_cancel] at hr
    exact (qiinc_logSlope_bounds_iff r.property.1 hr1).1.2 hr
  exact hb.not_ge (le_liminf_of_le (by isBoundedDefault) he)

/-- Matching power envelopes of a moment yield the full logarithmic slope limit. -/
theorem qiinc_tendsto_of_power_bounds
    {I : Ioc 0 ((3 : ℝ) ^ (-4 : ℤ)) → ℝ≥0∞} {a : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in comap Subtype.val (𝓝[>] (0 : ℝ)),
      ENNReal.ofReal (r.val ^ (a + ε)) ≤ I r ∧ I r ≤ ENNReal.ofReal (r.val ^ (a - ε))) :
    Tendsto (fun r ↦ ENNReal.log (I r) * ((Real.log r.val)⁻¹ : ℝ))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (a : EReal)) := by
  refine tendsto_order.2 ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨b, hxb, hba⟩ := EReal.lt_iff_exists_real_btwn.1 hx
    refine (h (a - b) (sub_pos.2 (EReal.coe_lt_coe_iff.1 hba))).mono fun r hr ↦ ?_
    have hr1 : r.val < 1 := r.property.2.trans_lt (by norm_num)
    exact hxb.trans_le ((qiinc_logSlope_bounds_iff r.property.1 hr1).1.2 (by simpa only [sub_sub_cancel] using hr.2))
  · obtain ⟨b, hab, hbx⟩ := EReal.lt_iff_exists_real_btwn.1 hx
    refine (h (b - a) (sub_pos.2 (EReal.coe_lt_coe_iff.1 hab))).mono fun r hr ↦ ?_
    have hr1 : r.val < 1 := r.property.2.trans_lt (by norm_num)
    exact ((qiinc_logSlope_bounds_iff r.property.1 hr1).2.2 (by simpa only [add_sub_cancel] using hr.1)).trans_lt hbx

end QuenchedIntermittency.Inc
