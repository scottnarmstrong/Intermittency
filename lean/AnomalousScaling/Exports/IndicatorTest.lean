module

public import AnomalousScaling.Prelim.HomogDet.CompareNorms
public import AnomalousScaling.Frozen.Defs.cube
import AnomalousScaling.Block.Defect12.Indicator
import AnomalousScaling.Prelim.Compare.FaceGeometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The test field of a subcube

AZ `sections/05-dissipation.tex` (*The intermittent field*, `IntermittentField`, Lemma 5.7(a)): for a subcube
`x' + □_{k-3} ⊆ x + □_k` and `|η| ≤ 1`, the field `(3^{3d} 1_{x'+□_{k-3}} - 1) η` has `W̲^{1/4,2}(x + □_k)`
norm at most `C 3^{-k/4}`. Same proof as `Block.blk_exists_indicator_test` (concentric cell of ratio 3), with
the Gagliardo bound `Block.blk_gagliardo_indicator` of a ball at an arbitrary centre; the containment is not
needed for the bound.
-/

public section

open MeasureTheory Homogenization Set
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg vecNorm_sq_eq_vecNormSq)
open scoped ENNReal Pointwise

namespace AnomalousScaling.Exports

variable {d : ℕ}

/-- **The test field of a subcube**: `‖(3^{3d} 1_{x'+□_{k-3}} - 1) η‖_{W̲^{1/4,2}(x+□_k)} ≤ C 3^{-k/4}`. -/
theorem exists_indicator_test_subcube (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x x' : Vec d) (k : ℤ), cube x' (k - 3) ⊆ cube x k →
      ∀ η : Vec d, vecNorm η ≤ 1 →
      let ψ : Vec d → Vec d := fun p ↦
        ((cube x' (k - 3)).indicator (fun _ ↦ (3 : ℝ) ^ (3 * d)) p - 1) • η
      MemVectorL2 (cube x k) ψ ∧ fracSeminorm (1 / 4) (cube x k) ψ ≠ ∞ ∧
        fracFullNorm (1 / 4) k (cube x k) ψ ≤ C * (3 : ℝ) ^ (-((k : ℝ) / 4)) := by
  obtain ⟨K, hK, H⟩ := Block.blk_gagliardo_indicator d
  set M : ℝ := (3 : ℝ) ^ (3 * d) with hM
  set A : ℝ := M ^ 2 * K with hA
  have hA0 : 0 ≤ A := mul_nonneg (sq_nonneg _) hK
  refine ⟨M + Real.sqrt A * (3 : ℝ) ^ (3 / 4 : ℝ) + 1, by positivity, ?_⟩
  intro x y k _ e he ψ
  set V := cube x k with hV
  set s : ℝ := (3 : ℝ) ^ (k - 3) with hs
  have hs0 : 0 < s := zpow_pos three_pos _
  have hVm : MeasurableSet V := (AnomalousScaling.compare_cube_domain x k).1.isOpen.measurableSet
  have hVfin : volume V ≠ ∞ := (AnomalousScaling.compare_cube_domain x k).2.2.1
  have hVvol : (volume V).toReal = ((3 : ℝ) ^ k) ^ d :=
    (AnomalousScaling.compare_cube_domain x k).2.2.2
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hVfin
  have hesq : vecNormSq e ≤ 1 := by
    rw [← vecNorm_sq_eq_vecNormSq]
    exact pow_le_one₀ (vecNorm_nonneg _) he
  have hQm : MeasurableSet (cube y (k - 3)) := (AnomalousScaling.compare_cube_domain y (k - 3)).1.isOpen.measurableSet
  set η : Vec d → ℝ := fun p ↦ (cube y (k - 3)).indicator (fun _ ↦ M) p - 1 with hη
  have hηm : Measurable η := (measurable_const.indicator hQm).sub_const _
  have h3d : (1 : ℝ) ≤ M := one_le_pow₀ (by norm_num)
  have hηsq : ∀ p, η p ^ 2 ≤ (M) ^ 2 := fun p ↦ by
    refine sq_le_sq' ?_ ?_ <;> by_cases hp : p ∈ cube y (k - 3) <;>
      simp only [hη, indicator_of_mem, indicator_of_notMem, hp, not_false_eq_true] <;>
      linarith only [h3d]
  have hsq : ∀ (t : ℝ), vecNormSq (t • e) = t ^ 2 * vecNormSq e := fun t ↦ by
    simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hψL2 : MemVectorL2 V ψ := by
    refine memLp_pi_iff.2 fun i ↦ MemLp.of_bound
      ((hηm.mul_const (e i)).aestronglyMeasurable) (M * |e i|)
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
        ENNReal.ofReal ((M) ^ 2) *
          {p : Vec d × Vec d |
            ¬(p.1 ∈ Metric.ball y (s / 2) ↔ p.2 ∈ Metric.ball y (s / 2))}.indicator
            (fun p ↦ ENNReal.ofReal ‖p.1 - p.2‖ ^ (-((d : ℝ) + 1 / 2))) (x, z) := fun x z ↦ by
      have hball : cube y (k - 3) = Metric.ball y (s / 2) := Block.blk_cube_eq_ball y (k - 3)
      have hdiff : ψ x - ψ z = (η x - η z) • e := (sub_smul _ _ _).symm
      by_cases h : (x ∈ cube y (k - 3) ↔ z ∈ cube y (k - 3))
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
      have hle : (η x - η z) ^ 2 ≤ (M) ^ 2 := by
        by_cases hx : x ∈ cube y (k - 3)
        · have hz : z ∉ cube y (k - 3) := fun hz ↦ h (iff_of_true hx hz)
          simp only [hη, indicator_of_mem hx, indicator_of_notMem hz]
          exact le_of_eq (by ring)
        · have hz : z ∈ cube y (k - 3) := by_contra fun hz ↦ h (iff_of_false hx hz)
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
  have hL2 : Real.sqrt (volumeAverage V fun p ↦ vecNormSq (ψ p)) ≤ M := by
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
      (3 : ℝ) ^ (3 / 4 : ℝ) * (3 : ℝ) ^ (-((k : ℝ) / 4)) := by
    rw [hs, ← Real.rpow_intCast, ← Real.rpow_mul zero_le_three, ← Real.rpow_add three_pos]
    congr 1
    push_cast
    ring
  have h4 : (3 : ℝ) ^ (-(1 / 4 * (k : ℝ))) =
      (3 : ℝ) ^ (-((k : ℝ) / 4)) := by
    congr 1
    ring
  have hfr : (fracSeminorm (1 / 4) V ψ).toReal ≤ Real.sqrt A * s ^ (-(1 / 4 : ℝ)) :=
    ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hs0.le _)) hfrac
  rw [fracFullNorm, h4]
  rw [h3] at hfr
  have h5 : 0 ≤ (3 : ℝ) ^ (-((k : ℝ) / 4)) := Real.rpow_nonneg zero_le_three _
  refine (add_le_add (mul_le_mul_of_nonneg_left hL2 h5) hfr).trans ?_
  nlinarith only [h5]


end AnomalousScaling.Exports
