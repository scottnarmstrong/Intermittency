module

public import AnomalousScaling.Prelim.HomogDet.CompareNorms
public import AnomalousScaling.Frozen.Defs.cube
public import Homogenization.Sobolev.L2Ambient
import AnomalousScaling.Prelim.Compare.FaceGeometry
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# The test field of the bottom cube

AZ `sections/10-block.tex:102-106`: with `V = y + □_{n+1}` and the cell `y + □_n`, the field
`η e`, `η = 3^d 1_{cell} - 1`, satisfies `‖η e‖_{W̲^{1/4,2}(V)} ≤ C 3^{-(n+1)/4}`, "as indicators
of cubes lie in `W^{1/4,2}`".
-/

public section

open MeasureTheory Homogenization Set
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg vecNorm_sq_eq_vecNormSq)
open scoped ENNReal Pointwise

namespace AnomalousScaling.Block

variable {d : ℕ}

/-- The cube `y + □_l` is the ball of the supremum norm. -/
theorem blk_cube_eq_ball (y : Vec d) (l : ℤ) : cube y l = Metric.ball y ((3 : ℝ) ^ l / 2) := by
  have h : (0 : ℝ) < (3 : ℝ) ^ l / 2 := by positivity
  ext p
  rw [AnomalousScaling.compare_mem_cube, Metric.mem_ball, dist_pi_lt_iff h]
  simp only [Real.dist_eq]

/-- The integrand `‖h‖^{-d-1/2} min(2, 4d‖h‖)` is integrable. -/
private theorem blk_integrable_kernel [NeZero d] :
    Integrable fun h : Vec d ↦ ‖h‖ ^ (-((d : ℝ) + 1 / 2)) * min 2 (4 * d * ‖h‖) := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  rw [integrable_fun_norm_addHaar volume
    (f := fun t : ℝ ↦ t ^ (-((d : ℝ) + 1 / 2)) * min 2 (4 * d * t)), Module.finrank_fin_fun]
  have hpow : ∀ t : ℝ, 0 < t → t ^ (d - 1) * t ^ (-((d : ℝ) + 1 / 2)) = t ^ (-(3 / 2 : ℝ)) := by
    intro t ht
    rw [← Real.rpow_natCast, ← Real.rpow_add ht, Nat.cast_sub hd]
    congr 1
    push_cast
    ring
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ (d - 1) • (t ^ (-((d : ℝ) + 1 / 2)) * min 2 (4 * d * t))) volume :=
    Measurable.aestronglyMeasurable (by fun_prop)
  have hnorm : ∀ t : ℝ, 0 < t →
      ‖t ^ (d - 1) • (t ^ (-((d : ℝ) + 1 / 2)) * min 2 (4 * d * t))‖ =
        t ^ (-(3 / 2 : ℝ)) * min 2 (4 * d * t) := by
    intro t ht
    rw [smul_eq_mul, ← mul_assoc, hpow t ht, Real.norm_of_nonneg]
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (le_min zero_le_two (by positivity))
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have h : IntegrableOn (fun t : ℝ ↦ 4 * d * t ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).const_mul _
    refine h.mono' hmeas.restrict (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
    rw [hnorm t ht.1]
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.rpow_nonneg ht.1.le _)).trans_eq ?_
    have : t ^ (-(3 / 2 : ℝ)) * t = t ^ (-(1 / 2 : ℝ)) := by
      nth_rw 2 [← Real.rpow_one t]
      rw [← Real.rpow_add ht.1]
      norm_num
    rw [← this]
    ring
  · have h : IntegrableOn (fun t : ℝ ↦ 2 * t ^ (-(3 / 2 : ℝ))) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _
    refine h.mono' hmeas.restrict (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
    have ht0 : (0 : ℝ) < t := one_pos.trans ht
    rw [hnorm t ht0, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg ht0.le _)

/-- The measure of the set of `x ∈ B` with `x + h ∉ B`, for a ball `B` of side `s`. -/
private theorem blk_volume_ball_exit [NeZero d] (y h : Vec d) {s : ℝ} (hs : 0 < s) :
    volume {x | x ∈ Metric.ball y (s / 2) ∧ x + h ∉ Metric.ball y (s / 2)} ≤
      ENNReal.ofReal (min (s ^ d) (2 * d * ‖h‖ * s ^ (d - 1))) := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hvol : volume (Metric.ball y (s / 2)) = ENNReal.ofReal (s ^ d) := by
    rw [Real.volume_pi_ball y (by positivity), Fintype.card_fin]
    congr 2
    ring
  rw [ENNReal.ofReal_min]
  refine le_min ((measure_mono fun x hx ↦ hx.1).trans_eq hvol) ?_
  rcases lt_or_ge ‖h‖ (s / 2) with hh | hh
  swap
  · refine (measure_mono fun x hx ↦ hx.1).trans (hvol.trans_le (ENNReal.ofReal_le_ofReal ?_))
    have h1 : s ^ d = s * s ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
    have h2 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h3 : s ≤ 2 * d * ‖h‖ := by
      nlinarith only [hh, h2, norm_nonneg h, mul_nonneg (sub_nonneg.2 h2) (norm_nonneg h)]
    rw [h1]
    exact mul_le_mul_of_nonneg_right h3 (pow_nonneg hs.le _)
  have hsub : {x | x ∈ Metric.ball y (s / 2) ∧ x + h ∉ Metric.ball y (s / 2)} ⊆
      Metric.ball y (s / 2) \ Metric.ball y (s / 2 - ‖h‖) := by
    refine fun x hx ↦ ⟨hx.1, fun hx' ↦ hx.2 ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hx' ⊢
    rw [add_sub_right_comm]
    exact (norm_add_le _ _).trans_lt (by linarith only [hx'])
  refine (measure_mono hsub).trans ?_
  rw [measure_sdiff (Metric.ball_subset_ball (sub_le_self _ (norm_nonneg h)))
      Metric.isOpen_ball.measurableSet.nullMeasurableSet measure_ball_lt_top.ne, hvol,
    Real.volume_pi_ball y (sub_pos.2 hh), Fintype.card_fin,
    ← ENNReal.ofReal_sub _ (pow_nonneg (by linarith only [hh]) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hbern : 1 + (d : ℝ) * (-(2 * ‖h‖ / s)) ≤ (1 + -(2 * ‖h‖ / s)) ^ d := by
    refine one_add_mul_le_pow ?_ d
    have : 2 * ‖h‖ / s ≤ 1 := by
      rw [div_le_one hs]
      linarith only [hh]
    linarith only [this]
  have heq : (2 * (s / 2 - ‖h‖)) ^ d = s ^ d * (1 + -(2 * ‖h‖ / s)) ^ d := by
    rw [← mul_pow]
    congr 1
    field_simp
    ring
  have h1 : s ^ d = s * s ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
  have h2 := mul_le_mul_of_nonneg_left hbern (pow_nonneg hs.le d)
  have h3 : s ^ d * (1 + (d : ℝ) * (-(2 * ‖h‖ / s))) = s ^ d - 2 * d * ‖h‖ * s ^ (d - 1) := by
    rw [h1]
    field_simp
    ring
  linarith only [heq, h2, h3]

/-- The Gagliardo integral of the indicator of a cube of side `s`, over all of `ℝ^d`. -/
theorem blk_gagliardo_indicator (d : ℕ) [NeZero d] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (y : Vec d) (s : ℝ), 0 < s →
      (∫⁻ x : Vec d, ∫⁻ z : Vec d,
          {p : Vec d × Vec d |
            ¬(p.1 ∈ Metric.ball y (s / 2) ↔ p.2 ∈ Metric.ball y (s / 2))}.indicator
            (fun p ↦ ENNReal.ofReal ‖p.1 - p.2‖ ^ (-((d : ℝ) + 1 / 2))) (x, z)) ≤
        ENNReal.ofReal (K * s ^ ((d : ℝ) - 1 / 2)) := by
  set k : Vec d → ℝ := fun h ↦ ‖h‖ ^ (-((d : ℝ) + 1 / 2)) * min 2 (4 * d * ‖h‖) with hk
  have hk0 : ∀ h, 0 ≤ k h := fun h ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _) (le_min zero_le_two (by positivity))
  have hkint : Integrable k := blk_integrable_kernel
  refine ⟨∫ h, k h, integral_nonneg hk0, fun y s hs ↦ ?_⟩
  set Q := Metric.ball y (s / 2) with hQ
  set w : Vec d → ℝ≥0∞ := fun h ↦ ENNReal.ofReal ‖h‖ ^ (-((d : ℝ) + 1 / 2)) with hw
  set D : Set (Vec d × Vec d) := {p | ¬(p.1 ∈ Q ↔ p.1 + p.2 ∈ Q)} with hD
  have hDm : MeasurableSet D := by
    have h1 : MeasurableSet {p : Vec d × Vec d | p.1 ∈ Q} :=
      Metric.isOpen_ball.measurableSet.preimage measurable_fst
    have h2 : MeasurableSet {p : Vec d × Vec d | p.1 + p.2 ∈ Q} :=
      Metric.isOpen_ball.measurableSet.preimage (measurable_fst.add measurable_snd)
    have : D = (symmDiff {p : Vec d × Vec d | p.1 ∈ Q} {p | p.1 + p.2 ∈ Q}) := by
      ext p
      simp only [hD, mem_ofPred_eq, mem_symmDiff]
      tauto
    rw [this]
    exact h1.symmDiff h2
  have hwm : Measurable w := by fun_prop
  -- substitute `z = x + h` and integrate first in `x`
  have hsub : ∀ x : Vec d, (∫⁻ z, {p : Vec d × Vec d | ¬(p.1 ∈ Q ↔ p.2 ∈ Q)}.indicator
        (fun p ↦ ENNReal.ofReal ‖p.1 - p.2‖ ^ (-((d : ℝ) + 1 / 2))) (x, z)) =
      ∫⁻ h, D.indicator (fun p ↦ w p.2) (x, h) := fun x ↦ by
    rw [← lintegral_add_left_eq_self _ x]
    refine lintegral_congr fun h ↦ ?_
    classical
    simp only [Set.indicator_apply, hD, Set.mem_ofPred_eq, hw, sub_add_cancel_left, norm_neg]
  simp only [hsub]
  rw [lintegral_lintegral_swap
    (f := fun x h ↦ D.indicator (fun p : Vec d × Vec d ↦ w p.2) (x, h))
    ((hwm.comp measurable_snd).indicator hDm).aemeasurable]
  have hinner : ∀ h : Vec d, (∫⁻ x, D.indicator (fun p ↦ w p.2) (x, h)) ≤
      w h * ENNReal.ofReal (min (2 * s ^ d) (4 * d * ‖h‖ * s ^ (d - 1))) := fun h ↦ by
    set E := {x | x ∈ Q ∧ x + h ∉ Q} ∪ (fun x ↦ x + h) ⁻¹' {x | x ∈ Q ∧ x + -h ∉ Q} with hE
    have hle : ∀ x, D.indicator (fun p ↦ w p.2) (x, h) ≤ E.indicator (fun _ ↦ w h) x := by
      intro x
      by_cases hx : (x, h) ∈ D
      · have hxE : x ∈ E := by
          simp only [hD, mem_ofPred_eq] at hx
          by_cases hxQ : x ∈ Q
          · exact Or.inl ⟨hxQ, fun h' ↦ hx (iff_of_true hxQ h')⟩
          · refine Or.inr ⟨by_contra fun h' ↦ hx (iff_of_false hxQ h'), ?_⟩
            rwa [add_neg_cancel_right]
        rw [indicator_of_mem hx, indicator_of_mem hxE]
      · rw [indicator_of_notMem hx]
        exact zero_le
    refine (lintegral_mono hle).trans ((lintegral_indicator_const_le E (w h)).trans ?_)
    refine mul_le_mul' le_rfl ((measure_union_le _ _).trans ?_)
    rw [measure_preimage_add_right]
    refine (add_le_add (blk_volume_ball_exit y h hs) (blk_volume_ball_exit y (-h) hs)).trans_eq ?_
    rw [norm_neg, ← ENNReal.ofReal_add (le_min (by positivity) (by positivity))
      (le_min (by positivity) (by positivity))]
    congr 1
    rw [← two_mul, mul_min_of_nonneg _ _ zero_le_two]
    congr 1
    ring
  -- scale `h = s k`
  have hscale : ∀ h : Vec d, h ≠ 0 →
      w h * ENNReal.ofReal (min (2 * s ^ d) (4 * d * ‖h‖ * s ^ (d - 1))) =
        ENNReal.ofReal (s ^ (-(1 / 2 : ℝ)) * k (s⁻¹ • h)) := fun h hh ↦ by
    have hn : 0 < ‖h‖ := norm_pos_iff.2 hh
    have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
    have hsd : s ^ d = s ^ (d - 1) * s := by rw [← pow_succ, Nat.sub_add_cancel hd1]
    have hmin : min (2 * s ^ d) (4 * d * ‖h‖ * s ^ (d - 1)) =
        s ^ d * min 2 (4 * d * (s⁻¹ * ‖h‖)) := by
      rw [mul_min_of_nonneg _ _ (pow_nonneg hs.le d), mul_comm (s ^ d), hsd]
      congr 1
      field_simp
    have hpow : s ^ (-(1 / 2 : ℝ)) * (s⁻¹ * ‖h‖) ^ (-((d : ℝ) + 1 / 2)) =
        s ^ d * ‖h‖ ^ (-((d : ℝ) + 1 / 2)) := by
      rw [Real.mul_rpow (inv_nonneg.2 hs.le) hn.le, Real.inv_rpow hs.le,
        ← Real.rpow_neg hs.le, ← mul_assoc, ← Real.rpow_add hs, ← Real.rpow_natCast s d]
      congr 2
      ring
    simp only [hw]
    rw [ENNReal.ofReal_rpow_of_pos hn, ← ENNReal.ofReal_mul (Real.rpow_nonneg hn.le _), hmin]
    congr 1
    simp only [hk, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
    rw [← mul_assoc (s ^ (-(1 / 2 : ℝ))), hpow]
    ring
  have hne : ∀ᵐ h : Vec d, h ≠ 0 := by
    simp [ae_iff]
  refine (lintegral_mono_ae (hne.mono fun h hh ↦ (hinner h).trans_eq (hscale h hh))).trans_eq ?_
  have hint : Integrable fun h : Vec d ↦ s ^ (-(1 / 2 : ℝ)) * k (s⁻¹ • h) :=
    (hkint.comp_smul (inv_ne_zero hs.ne')).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun h ↦
      mul_nonneg (Real.rpow_nonneg hs.le _) (hk0 _)), integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume k hs.le, Module.finrank_fin_fun, smul_eq_mul,
    ← mul_assoc, ← Real.rpow_natCast s d, ← Real.rpow_add hs, mul_comm (∫ h, k h),
    show -(1 / 2 : ℝ) + (d : ℝ) = (d : ℝ) - 1 / 2 by ring]

/-- **The test field of the bottom cube** (`10:106`): for `|e| ≤ 1` the field
`(3^d 1_{y+□_n} - 1) e` has `W̲^{1/4,2}(y+□_{n+1})` norm at most `C 3^{-(n+1)/4}`. -/
theorem blk_exists_indicator_test (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (n : ℤ) (e : Vec d), vecNorm e ≤ 1 →
      let ψ : Vec d → Vec d := fun p ↦ ((cube y n).indicator (fun _ ↦ (3 : ℝ) ^ d) p - 1) • e
      MemVectorL2 (cube y (n + 1)) ψ ∧ fracSeminorm (1 / 4) (cube y (n + 1)) ψ ≠ ∞ ∧
        fracFullNorm (1 / 4) (n + 1) (cube y (n + 1)) ψ ≤
          C * (3 : ℝ) ^ (-(((n + 1 : ℤ) : ℝ) / 4)) := by
  obtain ⟨K, hK, H⟩ := blk_gagliardo_indicator d
  set A : ℝ := ((3 : ℝ) ^ d) ^ 2 * K with hA
  have hA0 : 0 ≤ A := mul_nonneg (sq_nonneg _) hK
  refine ⟨(3 : ℝ) ^ d + Real.sqrt A * (3 : ℝ) ^ (1 / 4 : ℝ) + 1, by positivity, ?_⟩
  intro y n e he ψ
  set V := cube y (n + 1) with hV
  set s : ℝ := (3 : ℝ) ^ n with hs
  have hs0 : 0 < s := zpow_pos three_pos _
  have hVm : MeasurableSet V := (AnomalousScaling.compare_cube_domain y (n + 1)).1.isOpen.measurableSet
  have hVfin : volume V ≠ ∞ := (AnomalousScaling.compare_cube_domain y (n + 1)).2.2.1
  have hVvol : (volume V).toReal = ((3 : ℝ) ^ (n + 1)) ^ d :=
    (AnomalousScaling.compare_cube_domain y (n + 1)).2.2.2
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hVfin
  have hesq : vecNormSq e ≤ 1 := by
    rw [← vecNorm_sq_eq_vecNormSq]
    exact pow_le_one₀ (vecNorm_nonneg _) he
  have hQm : MeasurableSet (cube y n) := (AnomalousScaling.compare_cube_domain y n).1.isOpen.measurableSet
  set η : Vec d → ℝ := fun p ↦ (cube y n).indicator (fun _ ↦ (3 : ℝ) ^ d) p - 1 with hη
  have hηm : Measurable η := (measurable_const.indicator hQm).sub_const _
  have h3d : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
  have hηsq : ∀ p, η p ^ 2 ≤ ((3 : ℝ) ^ d) ^ 2 := fun p ↦ by
    refine sq_le_sq' ?_ ?_ <;> by_cases hp : p ∈ cube y n <;>
      simp only [hη, indicator_of_mem, indicator_of_notMem, hp, not_false_eq_true] <;>
      linarith only [h3d]
  have hsq : ∀ (t : ℝ), vecNormSq (t • e) = t ^ 2 * vecNormSq e := fun t ↦ by
    simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hψL2 : MemVectorL2 V ψ := by
    refine memLp_pi_iff.2 fun i ↦ MemLp.of_bound
      ((hηm.mul_const (e i)).aestronglyMeasurable) ((3 : ℝ) ^ d * |e i|)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    change ‖η p * e i‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (abs_le_of_sq_le_sq (hηsq p) (zero_le_one.trans h3d)) (abs_nonneg _)
  -- the seminorm
  have hint : (∫⁻ x in V, ∫⁻ z in V, ENNReal.ofReal (vecNormSq (ψ x - ψ z)) *
        ENNReal.ofReal (vecNorm (x - z)) ^ (-((d : ℝ) + 2 * (1 / 4)))) ≤
      ENNReal.ofReal (A * s ^ ((d : ℝ) - 1 / 2)) := by
    have hpt : ∀ x z : Vec d, ENNReal.ofReal (vecNormSq (ψ x - ψ z)) *
          ENNReal.ofReal (vecNorm (x - z)) ^ (-((d : ℝ) + 2 * (1 / 4))) ≤
        ENNReal.ofReal (((3 : ℝ) ^ d) ^ 2) *
          {p : Vec d × Vec d |
            ¬(p.1 ∈ Metric.ball y (s / 2) ↔ p.2 ∈ Metric.ball y (s / 2))}.indicator
            (fun p ↦ ENNReal.ofReal ‖p.1 - p.2‖ ^ (-((d : ℝ) + 1 / 2))) (x, z) := fun x z ↦ by
      have hball : cube y n = Metric.ball y (s / 2) := blk_cube_eq_ball y n
      have hdiff : ψ x - ψ z = (η x - η z) • e := (sub_smul _ _ _).symm
      by_cases h : (x ∈ cube y n ↔ z ∈ cube y n)
      · have h0 : η x - η z = 0 := by
          classical
          simp only [hη, Set.indicator_apply, h, sub_self]
        have h0' : vecNormSq (ψ x - ψ z) = 0 := by
          rw [hdiff, h0, hsq]
          ring
        rw [h0', ENNReal.ofReal_zero, zero_mul]
        exact zero_le
      rw [indicator_of_mem (show (x, z) ∈ {p : Vec d × Vec d |
        ¬(p.1 ∈ Metric.ball y (s / 2) ↔ p.2 ∈ Metric.ball y (s / 2))} by rwa [← hball])]
      have hle : (η x - η z) ^ 2 ≤ ((3 : ℝ) ^ d) ^ 2 := by
        by_cases hx : x ∈ cube y n
        · have hz : z ∉ cube y n := fun hz ↦ h (iff_of_true hx hz)
          simp only [hη, indicator_of_mem hx, indicator_of_notMem hz]
          exact le_of_eq (by ring)
        · have hz : z ∈ cube y n := by_contra fun hz ↦ h (iff_of_false hx hz)
          simp only [hη, indicator_of_mem hz, indicator_of_notMem hx]
          exact le_of_eq (by ring)
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) ?_
      · rw [hdiff, hsq]
        exact (mul_le_mul hle hesq (vecNormSq_nonneg _) (sq_nonneg _)).trans_eq (mul_one _)
      · rw [show -((d : ℝ) + 2 * (1 / 4)) = -((d : ℝ) + 1 / 2) by ring, ENNReal.rpow_neg,
          ENNReal.rpow_neg]
        refine ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_)
          (by positivity))
        refine (pi_norm_le_iff_of_nonneg (vecNorm_nonneg _)).2 fun i ↦ ?_
        rw [Real.norm_eq_abs]
        exact AnomalousScaling.compare_abs_le_vecNorm _ i
    refine (setLIntegral_le_lintegral _ _).trans ?_
    refine (lintegral_mono fun x ↦
      (setLIntegral_le_lintegral _ _).trans (lintegral_mono (hpt x))).trans ?_
    simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl (H y s hs0)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _), hA, mul_assoc]
  have hfrac : fracSeminorm (1 / 4) V ψ ≤
      ENNReal.ofReal (Real.sqrt A * s ^ (-(1 / 4 : ℝ))) := by
    unfold fracSeminorm
    have hV' : (volume V)⁻¹ ≤ ENNReal.ofReal (s ^ (-(d : ℝ))) := by
      rw [Real.rpow_neg hs0.le, Real.rpow_natCast, ENNReal.ofReal_inv_of_pos (pow_pos hs0 _)]
      refine ENNReal.inv_le_inv.2 ?_
      rw [← ENNReal.ofReal_toReal hVfin, hVvol]
      exact ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ hs0.le (zpow_le_zpow_right₀ (by norm_num) (by lia)) _)
    refine (ENNReal.rpow_le_rpow (mul_le_mul' hV' hint) (by norm_num)).trans_eq ?_
    have hmul : s ^ (-(d : ℝ)) * (A * s ^ ((d : ℝ) - 1 / 2)) =
        A * (s ^ (-(1 / 4 : ℝ))) ^ 2 := by
      rw [mul_left_comm, ← Real.rpow_add hs0, ← Real.rpow_natCast (s ^ (-(1 / 4 : ℝ))) 2,
        ← Real.rpow_mul hs0.le]
      congr 2
      push_cast
      ring
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _), hmul,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hA0 (sq_nonneg _)) (by norm_num),
      ← Real.sqrt_eq_rpow, Real.sqrt_mul hA0, Real.sqrt_sq (Real.rpow_nonneg hs0.le _)]
  have hfin : fracSeminorm (1 / 4) V ψ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfrac
  refine ⟨hψL2, hfin, ?_⟩
  have hL2 : Real.sqrt (volumeAverage V fun p ↦ vecNormSq (ψ p)) ≤ (3 : ℝ) ^ d := by
    have hVpos : 0 < (volume V).toReal := by
      rw [hVvol]
      positivity
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    rw [volumeAverage, inv_mul_le_iff₀ hVpos, mul_comm]
    refine (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const
      hVfin.lt_top fun p _ ↦ ?_)
    rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
    change vecNormSq (η p • e) ≤ _
    rw [hsq]
    exact (mul_le_mul (hηsq p) hesq (vecNormSq_nonneg _) (sq_nonneg _)).trans_eq (mul_one _)
  have h3 : s ^ (-(1 / 4 : ℝ)) =
      (3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (-(((n + 1 : ℤ) : ℝ) / 4)) := by
    rw [hs, ← Real.rpow_intCast, ← Real.rpow_mul zero_le_three, ← Real.rpow_add three_pos]
    congr 1
    push_cast
    ring
  have h4 : (3 : ℝ) ^ (-(1 / 4 * ((n + 1 : ℤ) : ℝ))) =
      (3 : ℝ) ^ (-(((n + 1 : ℤ) : ℝ) / 4)) := by
    congr 1
    ring
  have hfr : (fracSeminorm (1 / 4) V ψ).toReal ≤ Real.sqrt A * s ^ (-(1 / 4 : ℝ)) :=
    ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hs0.le _)) hfrac
  rw [fracFullNorm, h4]
  rw [h3] at hfr
  have h5 : 0 ≤ (3 : ℝ) ^ (-(((n + 1 : ℤ) : ℝ) / 4)) := Real.rpow_nonneg zero_le_three _
  refine (add_le_add (mul_le_mul_of_nonneg_left hL2 h5) hfr).trans ?_
  nlinarith only [h5]

end AnomalousScaling.Block
