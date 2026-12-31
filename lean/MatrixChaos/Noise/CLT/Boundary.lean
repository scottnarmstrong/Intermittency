module

public import MatrixChaos.Noise.CLT.Decomp
public import MatrixChaos.Noise.CLT.Cubes
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! # The boundary layers of the cubes carry little mass

`sections/10-pf-noise.tex:38–40`: `∫_{B(0,R)} |Φ|² - Σ_Q ∫_{Q'} |Φ|² ≤ F² |⋃ (Q ∖ Q')|`, and the
latter is at most `(2d/L)(2R+3)^d` when `L e^{-n} ≤ 1`. -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

theorem integrable_frobNorm_sq {R F : ℝ} (hΦ : IsAdm R F Φ) :
    Integrable (fun x => frobNorm (Φ x) ^ 2) := by
  have hm : Measurable fun x => frobNorm (Φ x) ^ 2 := by
    simp only [frobNorm_sq_eq_sum_entries]
    exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
      (hΦ.1.eval.eval).pow_const 2
  refine Integrable.mono' (g := (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator
    fun _ => F ^ 2) ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).2
      (integrableOn_const measure_ball_lt_top.ne)) hm.aestronglyMeasurable (.of_forall fun x => ?_)
  by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R
  · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (frobNorm_nonneg _) (hΦ.2.1 x) 2
  · simp [hx, hΦ.2.2 x hx, frobNorm, frob]

/-- The mass of `|Φ|²` outside the inner cubes is at most `F²` times the volume of the layers. -/
theorem integral_sub_sum_le {R F : ℝ} (hΦ : IsAdm R F Φ) {r L : ℝ} (hr : 0 < r) (hL : 2 ≤ L) :
    (∫ x, frobNorm (Φ x) ^ 2) - ∑ a ∈ cubeIndexBox d R (L * r),
        ∫ x in innerCube r L a, frobNorm (Φ x) ^ 2 ≤
      F ^ 2 * ((cubeIndexBox d R (L * r)).card * (2 * d / L * (L * r) ^ d)) := by
  have hL0 : 0 < L := by linarith
  have hρ : 0 < L * r := mul_pos hL0 hr
  set T := cubeIndexBox d R (L * r)
  set G := ⋃ a ∈ T, innerCube r L a
  set W := ⋃ a ∈ T, (outerCube (L * r) a \ innerCube r L a)
  have hint := integrable_frobNorm_sq hΦ
  have hG : MeasurableSet G := T.measurableSet_biUnion fun a _ => measurableSet_innerCube r L a
  have hW : MeasurableSet W := T.measurableSet_biUnion fun a _ =>
    (measurableSet_outerCube _ a).diff (measurableSet_innerCube r L a)
  have hWfin : volume W ≠ ∞ := by
    refine (measure_biUnion_lt_top T.finite_toSet fun a _ => lt_of_le_of_lt
      (measure_mono Set.sdiff_subset) ?_).ne
    rw [volume_outerCube hρ]; exact ENNReal.ofReal_lt_top
  have hsum : ∑ a ∈ T, ∫ x in innerCube r L a, frobNorm (Φ x) ^ 2 = ∫ x in G, frobNorm (Φ x) ^ 2 :=
    (integral_biUnion_finset T (fun a _ => measurableSet_innerCube r L a)
      (fun a _ b _ hab => (disjoint_outerCube hρ hab).mono (innerCube_subset_outerCube hr a)
        (innerCube_subset_outerCube hr b)) fun a _ => hint.integrableOn).symm
  have hc := integral_add_compl hG hint
  rw [hsum]
  have h2 : ∫ x in Gᶜ, frobNorm (Φ x) ^ 2 ≤ F ^ 2 * (volume W).toReal := by
    rw [← integral_indicator hG.compl]
    have : F ^ 2 * (volume W).toReal = ∫ x, W.indicator (fun _ => F ^ 2) x := by
      rw [integral_indicator hW, setIntegral_const]; simp [mul_comm, Measure.real]
    rw [this]
    refine integral_mono (hint.indicator hG.compl)
      ((integrable_indicator_iff hW).2 (integrableOn_const hWfin)) fun x => ?_
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R
    · by_cases hxG : x ∈ G
      · simp only [hxG, not_true_eq_false, Set.mem_compl_iff,
          not_false_eq_true, Set.indicator_of_notMem]
        exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) x
      · obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.1 (ball_subset_iUnion_outerCube hρ R hx)
        have hxW : x ∈ W := Set.mem_iUnion₂.2 ⟨a, ha, hxa, fun h => hxG (Set.mem_iUnion₂.2 ⟨a, ha, h⟩)⟩
        rw [Set.indicator_of_mem hxW, Set.indicator_of_mem hxG]
        exact pow_le_pow_left₀ (frobNorm_nonneg _) (hΦ.2.1 x) 2
    · classical
      have h0 : frobNorm (Φ x) ^ 2 = 0 := by simp [hΦ.2.2 x hx, frobNorm, frob]
      calc _ ≤ (0 : ℝ) := by rw [Set.indicator_apply]; split_ifs <;> simp [h0]
        _ ≤ _ := Set.indicator_nonneg (fun _ _ => sq_nonneg _) x
  have h3 := volume_boundary_le (d := d) hr hL T
  have hF2 : 0 ≤ F ^ 2 := sq_nonneg _
  calc _ ≤ F ^ 2 * (volume W).toReal := by
        have : (∫ x, frobNorm (Φ x) ^ 2) - ∫ x in G, frobNorm (Φ x) ^ 2 = ∫ x in Gᶜ, frobNorm (Φ x) ^ 2 := by
          exact sub_eq_of_eq_add' hc.symm
        rw [this]; exact h2
    _ ≤ _ := by gcongr

/-- The layers have volume at most `(2d/L)(2R+3)^d` when `L r ≤ 1`. -/
theorem integral_sub_sum_le_two {R F : ℝ} (hΦ : IsAdm R F Φ) (hR : 0 ≤ R) {r L : ℝ} (hr : 0 < r)
    (hL : 2 ≤ L) (hrL : L * r ≤ 1) :
    (∫ x, frobNorm (Φ x) ^ 2) - ∑ a ∈ cubeIndexBox d R (L * r),
        ∫ x in innerCube r L a, frobNorm (Φ x) ^ 2 ≤ F ^ 2 * (2 * d / L * (2 * R + 3) ^ d) := by
  have hL0 : 0 < L := by linarith
  refine (integral_sub_sum_le hΦ hr hL).trans ?_
  have hcard := card_cubeIndexBox_mul_le (d := d) (mul_pos hL0 hr) hR
  have hcard' : ((cubeIndexBox d R (L * r)).card : ℝ) * (L * r) ^ d ≤ (2 * R + 3) ^ d :=
    hcard.trans (pow_le_pow_left₀ (by positivity) (by linarith) d)
  calc _ = F ^ 2 * (2 * d / L * (((cubeIndexBox d R (L * r)).card : ℝ) * (L * r) ^ d)) := by ring
    _ ≤ _ := by gcongr

end MatrixChaos.Noise
