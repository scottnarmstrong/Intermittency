module

public import AnomalousScaling.Prelim.ShellLocal.Interior
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The interior value and increment bounds

The two bounds of (e.pre.local), `05-preliminaries.tex:490–495`, for the representative `shellRep`
in a ball inside the domain.
-/

public section

open Homogenization MeasureTheory Set
open scoped BigOperators ContDiff

namespace AnomalousScaling.Prelim.ShellLocal

variable {d : ℕ}

private theorem norm_ofVec_le_sum (V : Vec d) : ‖HilbertVec.ofVec V‖ ≤ ∑ i, |V i| := by
  rw [← euclideanNorm_eq_norm_ofVec]
  refine (sq_le_sq₀ (euclideanNorm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)).1 ?_
  rw [euclideanNorm_sq]
  refine le_trans (le_of_eq ?_) (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg (V i))
  change ∑ i, V i * V i = ∑ i, |V i| ^ 2
  simp only [← pow_two, sq_abs]

private theorem norm_ofVec_lt_of_mem_euclideanBall {x y : Vec d} {R : ℝ} (hR : 0 ≤ R)
    (h : y ∈ euclideanBall x R) : ‖HilbertVec.ofVec (y - x)‖ < R := by
  rw [← euclideanNorm_eq_norm_ofVec]
  refine lt_of_pow_lt_pow_left₀ 2 hR ?_
  rw [euclideanNorm_sq]
  exact h

private theorem mem_euclideanBall_of_norm_ofVec_lt {x y : Vec d} {R : ℝ}
    (h : ‖HilbertVec.ofVec (y - x)‖ < R) : y ∈ euclideanBall x R := by
  change vecNormSq (y - x) < R ^ 2
  rw [← euclideanNorm_sq, euclideanNorm_eq_norm_ofVec]
  exact pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero

/-- The volume factor of a ball of radius `2t` against the height of a kernel of scale `t`. -/
theorem inv_pow_mul_rpow_four_mul (d : ℕ) {t : ℝ} (ht : 0 < t) :
    (t ^ d)⁻¹ * (2 * (2 * t)) ^ ((d : ℝ) / 2) = 2 ^ d * t ^ (-(d : ℝ) / 2) := by
  have h4 : (2 * (2 : ℝ)) ^ ((d : ℝ) / 2) = 2 ^ d := by
    rw [← pow_two, ← Real.rpow_natCast_mul zero_le_two, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  rw [← mul_assoc 2 2 t, Real.mul_rpow (by norm_num) ht.le, h4, ← Real.rpow_natCast t,
    ← Real.rpow_neg ht.le, mul_left_comm, ← Real.rpow_add ht]
  congr 2
  ring

/-- The mass of one gradient component on a ball, by Cauchy–Schwarz. -/
private theorem setIntegral_abs_gradExt_le {U : Set (Vec d)} (u : H1Function U) (i : Fin d)
    {x : Vec d} {R : ℝ} (hR : 0 ≤ R) (hsub : euclideanBall x R ⊆ U) :
    IntegrableOn (gradExt u i) (euclideanBall x R) ∧
      ∫ y in euclideanBall x R, |gradExt u i y| ≤
        (2 * R) ^ ((d : ℝ) / 2) *
          (eLpNorm (fun y => HilbertVec.ofVec (u.grad y)) 2
            (volume.restrict (euclideanBall x R))).toReal := by
  set E := euclideanBall x R with hE
  have hEm : MeasurableSet E := (isOpen_euclideanBall x R).measurableSet
  have hball : E ⊆ Metric.closedBall x R := by
    rcases hR.eq_or_lt with rfl | h
    · intro y hy
      change euclideanSqDist y x < 0 ^ 2 at hy
      rw [zero_pow two_ne_zero] at hy
      exact absurd hy (not_lt_of_ge (vecNormSq_nonneg _))
    · exact (euclideanBall_subset_metricBall h).trans Metric.ball_subset_closedBall
  have hfin : volume E < ⊤ := (measure_mono hball).trans_lt measure_closedBall_lt_top
  have : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.2 hfin.ne
  have heq : gradExt u i =ᵐ[volume.restrict E] fun y => u.grad y i := by
    filter_upwards [ae_restrict_mem hEm] with y hy using indicator_of_mem (hsub hy) _
  have h2 : MemLp (fun y => u.grad y i) 2 (volume.restrict E) :=
    (u.gradMemL2 i).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hV : MemLp (fun y => HilbertVec.ofVec (u.grad y)) 2 (volume.restrict E) :=
    (memHilbertVectorL2_hilbertifyVecField u.grad_memVectorL2).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  have h1 : Integrable (fun y => u.grad y i) (volume.restrict E) := h2.integrable one_le_two
  refine ⟨h1.congr heq.symm, ?_⟩
  have hcomp : eLpNorm (fun y => u.grad y i) 1 (volume.restrict E) ≤
      eLpNorm (fun y => HilbertVec.ofVec (u.grad y)) 2 (volume.restrict E) *
        (volume E) ^ (1 / 2 : ℝ) := by
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two
      h2.aestronglyMeasurable).trans ?_
    rw [Measure.restrict_apply_univ]
    norm_num
    gcongr
    exact eLpNorm_mono h2.aestronglyMeasurable fun y =>
      PiLp.norm_apply_le (HilbertVec.ofVec (u.grad y)) i
  have hvol : volume E ≤ ENNReal.ofReal ((2 * R) ^ d) := by
    refine (measure_mono hball).trans_eq ?_
    rw [Real.volume_pi_closedBall x hR, Fintype.card_fin]
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top hV.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))
    (hcomp.trans (mul_le_mul_right (ENNReal.rpow_le_rpow hvol (by norm_num)) _))
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), eLpNorm_one_eq_lintegral_enorm,
    ← integral_norm_eq_lintegral_enorm h2.aestronglyMeasurable, mul_one_div, mul_comm] at h3
  · refine le_trans (le_of_eq (integral_congr_ae ?_)) h3
    filter_upwards [heq] with y hy
    rw [hy, Real.norm_eq_abs]
  · exact h2.aestronglyMeasurable

private theorem intervalIntegral_min_one_div {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) :
    IntervalIntegrable (fun s : ℝ => min 1 (r / s)) volume 0 t ∧
      ∫ s in (0 : ℝ)..t, min 1 (r / s) = r * (1 + Real.log (t / r)) := by
  have h1 : EqOn (fun s : ℝ => min 1 (r / s)) (fun _ => 1) (Ioo 0 r) := fun s hs =>
    min_eq_left ((one_le_div hs.1).2 hs.2.le)
  have h2 : EqOn (fun s : ℝ => min 1 (r / s)) (fun s => r * s⁻¹) (uIcc r t) := fun s hs => by
    rw [uIcc_of_le hrt] at hs
    have hs0 : 0 < s := hr.trans_le hs.1
    change min 1 (r / s) = r * s⁻¹
    rw [← div_eq_mul_inv]
    exact min_eq_right ((div_le_one hs0).2 hs.1)
  have hne : ∀ s ∈ uIcc r t, s ≠ 0 := fun s hs => by
    rw [uIcc_of_le hrt] at hs
    exact (hr.trans_le hs.1).ne'
  have hi1 : IntervalIntegrable (fun s : ℝ => min 1 (r / s)) volume 0 r := by
    refine (intervalIntegrable_const (c := (1 : ℝ))).congr_ae ?_
    rw [uIoc_of_le hr.le, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using (h1 hs).symm
  have hi2 : IntervalIntegrable (fun s : ℝ => min 1 (r / s)) volume r t :=
    ((continuousOn_const.mul (continuousOn_id.inv₀ hne)).congr h2).intervalIntegrable
  refine ⟨hi1.trans hi2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo h1, intervalIntegral.integral_congr h2,
    intervalIntegral.integral_const_mul, integral_inv_of_pos hr (hr.trans_le hrt)]
  simp [hr.le]
  ring

/-- (e.pre.local) in a ball inside the domain, for the representative `shellRep`. -/
theorem exists_shellRep_bounds (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)), IsOpen U → ∀ (u : H1Function U) (g : Vec d → ℝ) (M : ℝ),
      Measurable g → (∀ y, |g y| ≤ M) → ∀ (t : ℝ), 0 < t → ∀ x : Vec d,
        euclideanBall x (2 * t) ⊆ U →
        ‖HilbertVec.ofVec (shellRep u g t x)‖ ≤ C * (t ^ (-(d : ℝ) / 2) *
            (eLpNorm (fun y => HilbertVec.ofVec (u.grad y)) 2
              (volume.restrict (euclideanBall x (2 * t)))).toReal + t * M) ∧
        ∀ x' : Vec d, 0 < ‖HilbertVec.ofVec (x - x')‖ → ‖HilbertVec.ofVec (x - x')‖ ≤ t / 2 →
          ‖HilbertVec.ofVec (shellRep u g t x - shellRep u g t x')‖ ≤
            C * ‖HilbertVec.ofVec (x - x')‖ * (t ^ (-1 - (d : ℝ) / 2) *
              (eLpNorm (fun y => HilbertVec.ofVec (u.grad y)) 2
                (volume.restrict (euclideanBall x (2 * t)))).toReal +
              (1 + Real.log (t / ‖HilbertVec.ofVec (x - x')‖)) * M) := by
  have hK := contDiff_shellKernel (d := d)
  have hs : ∀ z : Vec d, 1 ≤ vecNormSq z → shellKernel d z = 0 := fun _ h => shellKernel_eq_zero h
  obtain ⟨B, hB⟩ := hK.continuous.bounded_above_of_compact_support
    (hasCompactSupport_of_eq_zero_of_one_le hs)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨L, hL⟩ := (hK.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).lipschitzWith_of_hasCompactSupport
    (hasCompactSupport_of_eq_zero_of_one_le hs) one_ne_zero
  have hQ := fun i : Fin d => exists_abs_scaleAvg_sub_le_of_bound
    ((contDiff_forceKernel (d := d) i).of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
    (fun _ h => forceKernel_eq_zero i h)
  choose CQ hCQ0 hCQ using hQ
  let I : Fin d → ℝ := fun i => ∫ z, |forceKernel d i z|
  have hI : ∀ i, 0 ≤ I i := fun i => integral_nonneg fun _ => abs_nonneg _
  let A : ℝ := B * 2 ^ d + L * 2 ^ d + ∑ i, (I i + CQ i)
  have hA : 0 ≤ ∑ i, (I i + CQ i) := Finset.sum_nonneg fun i _ => add_nonneg (hI i) (hCQ0 i)
  have hBA : B * 2 ^ d ≤ A := by
    have : 0 ≤ (L : ℝ) * 2 ^ d := by positivity
    simp only [A]; linarith only [this, hA]
  have hLA : (L : ℝ) * 2 ^ d ≤ A := by
    have : 0 ≤ B * 2 ^ d := by positivity
    simp only [A]; linarith only [this, hA]
  have hIA : ∀ i, I i ≤ A ∧ CQ i ≤ A := fun i => by
    have h := Finset.single_le_sum (fun j _ => add_nonneg (hI j) (hCQ0 j)) (Finset.mem_univ i)
    have h1 : 0 ≤ B * 2 ^ d := by positivity
    have h2 : 0 ≤ (L : ℝ) * 2 ^ d := by positivity
    have h3 := hI i
    have h4 := hCQ0 i
    simp only [A]
    exact ⟨by linarith only [h, h1, h2, h4], by linarith only [h, h1, h2, h3]⟩
  have hA0 : 0 ≤ A := le_trans (by positivity) hBA
  refine ⟨d * A + 1, by positivity, fun U hU u g M hg hM t ht x hsub => ?_⟩
  set N : ℝ := (eLpNorm (fun y => HilbertVec.ofVec (u.grad y)) 2
    (volume.restrict (euclideanBall x (2 * t)))).toReal with hN
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hmass : ∀ i, IntegrableOn (gradExt u i) (euclideanBall x (2 * t)) ∧
      (t ^ d)⁻¹ * ∫ y in euclideanBall x (2 * t), |gradExt u i y| ≤
        2 ^ d * t ^ (-(d : ℝ) / 2) * N := by
    intro i
    obtain ⟨h1, h2⟩ := setIntegral_abs_gradExt_le u i (by positivity : 0 ≤ 2 * t) hsub
    refine ⟨h1, (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_⟩
    rw [← mul_assoc, inv_pow_mul_rpow_four_mul d ht]
  have hsubt : euclideanBall x t ⊆ euclideanBall x (2 * t) := fun y hy =>
    mem_euclideanBall_of_norm_ofVec_lt
      ((norm_ofVec_lt_of_mem_euclideanBall ht.le hy).trans_le (by linarith))
  have hsum : ∀ (V : Vec d) (b : ℝ), 0 ≤ b → (∀ i, |V i| ≤ A * b) →
      ‖HilbertVec.ofVec V‖ ≤ (d * A + 1) * b := by
    intro V b hb h
    refine (norm_ofVec_le_sum V).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hb
  refine ⟨hsum _ _ (by positivity) fun i => ?_, fun x' hr hrt => ?_⟩
  · have h1 : |scaleAvg (shellKernel d) (gradExt u i) t x| ≤ A * (t ^ (-(d : ℝ) / 2) * N) := by
      refine (abs_scaleAvg_le_setIntegral hs (fun z => hB z) ht (hmass i).1 hsubt).trans ?_
      rw [mul_comm _ B, mul_assoc]
      refine (mul_le_mul_of_nonneg_left (hmass i).2 hB0).trans ?_
      rw [show B * (2 ^ d * t ^ (-(d : ℝ) / 2) * N) = B * 2 ^ d * (t ^ (-(d : ℝ) / 2) * N) by ring]
      exact mul_le_mul_of_nonneg_right hBA (by positivity)
    have h2 : |∫ s in (0 : ℝ)..t, scaleAvg (forceKernel d i) g s x| ≤ A * (t * M) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
        (f := fun s => scaleAvg (forceKernel d i) g s x) (C := M * I i) fun s hs => by
          rw [uIoc_of_le ht.le] at hs
          exact abs_scaleAvg_le_of_bound (contDiff_forceKernel i).continuous
            (fun _ h => forceKernel_eq_zero i h) hM hs.1 x
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos ht] at h
      refine h.trans ?_
      rw [show M * I i * t = I i * (t * M) by ring]
      exact mul_le_mul_of_nonneg_right (hIA i).1 (by positivity)
    rw [mul_add]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  set r : ℝ := ‖HilbertVec.ofVec (x - x')‖ with hrdef
  have hrt' : r ≤ t := hrt.trans (by linarith)
  have hlog : 0 ≤ Real.log (t / r) := Real.log_nonneg ((one_le_div hr).2 hrt')
  have hxx : ‖x - x'‖ ≤ r := HilbertVec.norm_le_norm_ofVec (x - x')
  rw [mul_assoc]
  refine (hsum _ (r * (t ^ (-1 - (d : ℝ) / 2) * N + (1 + Real.log (t / r)) * M))
    (by positivity) fun i => ?_).trans_eq rfl
  have hsubt' : euclideanBall x' t ⊆ euclideanBall x (2 * t) := fun y hy => by
    refine mem_euclideanBall_of_norm_ofVec_lt ?_
    have h1 := norm_ofVec_lt_of_mem_euclideanBall ht.le hy
    have h2 : ‖HilbertVec.ofVec (x' - x)‖ = r := by
      rw [hrdef, ← norm_neg]
      exact congrArg (‖·‖) (congrArg HilbertVec.ofVec (neg_sub x' x))
    rw [show y - x = (y - x') + (x' - x) from (sub_add_sub_cancel _ _ _).symm]
    change ‖HilbertVec.ofVec (y - x') + HilbertVec.ofVec (x' - x)‖ < 2 * t
    refine (norm_add_le _ _).trans_lt ?_
    linarith only [h1, h2, hrt, ht]
  have h1 : |scaleAvg (shellKernel d) (gradExt u i) t x -
      scaleAvg (shellKernel d) (gradExt u i) t x'| ≤
      A * (r * (t ^ (-1 - (d : ℝ) / 2) * N)) := by
    refine (abs_scaleAvg_sub_le_setIntegral hK.continuous hs hL
      (locallyIntegrable_gradExt hU u i) ht (hmass i).1 hsubt hsubt').trans ?_
    have hpow : t ^ (-1 - (d : ℝ) / 2) = t⁻¹ * t ^ (-(d : ℝ) / 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht]
      congr 1
      ring
    have h := mul_le_mul_of_nonneg_left (hmass i).2
      (by positivity : 0 ≤ (L : ℝ) * (‖x - x'‖ / t))
    calc
      _ = (L : ℝ) * (‖x - x'‖ / t) *
          ((t ^ d)⁻¹ * ∫ y in euclideanBall x (2 * t), |gradExt u i y|) := by ring
      _ ≤ (L : ℝ) * (r / t) * (2 ^ d * t ^ (-(d : ℝ) / 2) * N) :=
        h.trans (by gcongr)
      _ = L * 2 ^ d * (r * (t ^ (-1 - (d : ℝ) / 2) * N)) := by rw [hpow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hLA (by positivity)
  have h2 : |(∫ s in (0 : ℝ)..t, scaleAvg (forceKernel d i) g s x) -
      ∫ s in (0 : ℝ)..t, scaleAvg (forceKernel d i) g s x'| ≤
      A * (r * ((1 + Real.log (t / r)) * M)) := by
    obtain ⟨hint, hval⟩ := intervalIntegral_min_one_div hr hrt'
    rw [← intervalIntegral.integral_sub
      (intervalIntegrable_scaleAvg_forceKernel hg hM i x le_rfl ht.le)
      (intervalIntegrable_scaleAvg_forceKernel hg hM i x' le_rfl ht.le), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le ht.le
      (g := fun s => CQ i * M * min 1 (r / s)) (.of_forall fun s hs => ?_)
      (hint.const_mul _)).trans ?_
    · refine (hCQ i g hg.aestronglyMeasurable M hM s hs.1 x x').trans ?_
      have : 0 ≤ CQ i * M := mul_nonneg (hCQ0 i) hM0
      have hs0 : 0 < s := hs.1
      gcongr
    · rw [intervalIntegral.integral_const_mul, hval,
        show CQ i * M * (r * (1 + Real.log (t / r))) =
          CQ i * (r * ((1 + Real.log (t / r)) * M)) by ring]
      exact mul_le_mul_of_nonneg_right (hIA i).2 (by positivity)
  rw [mul_add, mul_add]
  refine le_trans (le_of_eq ?_) ((abs_sub _ _).trans (add_le_add h1 h2))
  simp only [shellRep, Pi.sub_apply]
  congr 1
  ring

end AnomalousScaling.Prelim.ShellLocal
