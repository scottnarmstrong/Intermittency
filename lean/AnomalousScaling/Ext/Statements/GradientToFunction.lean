module

public import AnomalousScaling.Ext.Statements.BesovProduct
public import AnomalousScaling.Ext.Statements.NegativeBesov
public import Homogenization.Sobolev.W1p.Definitions
import AnomalousScaling.Ext.Statements.GradientDiagonal
import AnomalousScaling.Ext.Statements.OverlapPoincare
import Homogenization.Besov.Negative
import Homogenization.Sobolev.W1p.BasicLemmas
import Homogenization.Sobolev.W1p.Translation
import Homogenization.Sobolev.Fractional.ShellGeometry

/-!
# The positive Besov seminorm of a function and the negative one of its gradient

Display (C.17) of ABK26 (Lemma C.2), for all `p ∈ [1, ∞)`, on every triadic cube, with the
overlapping cubes of (C.2) on the left: `[v]_{B^s_{p,∞}} ≤ C(d) p s^{-1} [∇v]_{B^{s-1}_{p,p}}` for
`v ∈ W^{1,p}`.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

/-- The term of the scale `k` on an overlapping cube. -/
private noncomputable def overlapTerm (S : TriadicCube d) (s p : ℝ) (F : Vec d → Vec d) (k : ℕ) :
    ℝ :=
  ((cubeScaleFactor S / 3 ^ k) ^ (1 - s) * overlapMeansNorm S p F k) ^ p

private theorem overlapTerm_nonneg (S : TriadicCube d) (s p : ℝ) (F : Vec d → Vec d) (k : ℕ) :
    0 ≤ overlapTerm S s p F k := by
  have := Gagliardo.cubeScaleFactor_pos' S
  exact Real.rpow_nonneg (mul_nonneg (by positivity) (overlapMeansNorm_nonneg _ _ _ _)) _

/-- The estimate on one overlapping cube. -/
private theorem exists_overlapOscillation_rpow_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q S : TriadicCube d) (j : ℕ), S ∈ ScalarOverlap.centersAtDepth Q j →
      ∀ (s p : ℝ), 0 < s → s ≤ 1 → 1 ≤ p → ∀ u : W1pFunction (openCubeSet Q) (ENNReal.ofReal p),
        overlapOscillation S (ENNReal.ofReal p) u ^ p ≤
          ENNReal.ofReal (C * p / s * ScalarOverlap.scaleFactor S ^ s) ^ p *
            ∑' k, ENNReal.ofReal (overlapTerm S s p u.grad k) := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_fluctuation_le_negBesov_diagonal d
  refine ⟨C * 4, by positivity, fun Q S j hS s p hs hs1 hp u ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  have hpE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using hp
  have hSpos := Gagliardo.cubeScaleFactor_pos' S
  set z := triadicCubeShift S
  set O := overlapOrigin S
  have hsub : translateSet z (openCubeSet O) ⊆ openCubeSet Q := by
    rw [← overlap_openCubeSet_eq_translateSet]
    exact ScalarOverlap.openCubeSet_subset_openCubeSet_of_mem_centersAtDepth hS
  have hopen : IsOpen (translateSet z (openCubeSet O)) := by
    rw [← overlap_openCubeSet_eq_translateSet]
    exact ScalarOverlap.isOpen_openCubeSet S
  obtain ⟨w, hwf, hwg⟩ : ∃ w : W1pFunction (openCubeSet O) (ENNReal.ofReal p),
      w.toFun = (fun x ↦ u (x + z)) ∧ w.grad = fun x ↦ u.grad (x + z) := by
    have h1 : ∃ w : W1pFunction (translateSet (-z) (translateSet z (openCubeSet O)))
        (ENNReal.ofReal p), w.toFun = (fun x ↦ u (x + z)) ∧ w.grad = fun x ↦ u.grad (x + z) :=
      ⟨(u.restrict hopen hsub).translate (-z),
        funext fun x ↦ congrArg u.toFun (sub_neg_eq_add x z),
        funext fun x ↦ congrArg u.grad (sub_neg_eq_add x z)⟩
    rwa [translateSet_translateSet, add_neg_cancel, translateSet_zero] at h1
  have hmeas : AEStronglyMeasurable (fun x ↦ u x) (ScalarOverlap.normalizedCubeMeasure S) := by
    have h1 : AEStronglyMeasurable (fun x ↦ u x) (volume.restrict (openCubeSet Q)) :=
      u.memLp.aestronglyMeasurable
    rw [ScalarOverlap.normalizedCubeMeasure, ScalarOverlap.cubeMeasure,
      ScalarOverlap.volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    exact (h1.mono_measure (Measure.restrict_mono
      (ScalarOverlap.openCubeSet_subset_openCubeSet_of_mem_centersAtDepth hS) le_rfl)).smul_measure _
  have hint : ∀ i, IntegrableOn (fun x ↦ w.grad x i) (cubeSet O) := fun i ↦ by
    rw [IntegrableOn, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    have : IsFiniteMeasure (volume.restrict (openCubeSet O)) := by
      rw [← volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
      exact isFiniteMeasure_restrict.2 (volume_cubeSet_lt_top O).ne
    exact (w.gradMemLp i).integrable hpE
  have h01 := cubeMeansNorm_zero_le_one O hp hint
  have hOS : cubeScaleFactor O = 3 * cubeScaleFactor S := cubeScaleFactor_overlapOrigin S
  set a : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (overlapTerm S s p u.grad k)
  set b : ℕ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal ((cubeScaleFactor O / 3 ^ k) ^ (1 - s) * cubeMeansNorm O p w.grad k) ^ p
  have hb : ∀ k, b (k + 1) = a k := by
    intro k
    have h1 : cubeScaleFactor O / 3 ^ (k + 1) = cubeScaleFactor S / 3 ^ k := by
      rw [hOS, pow_succ', mul_div_mul_left _ _ (by norm_num)]
    simp only [a, b, overlapTerm]
    rw [h1, ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg (by positivity) (cubeMeansNorm_nonneg _ _ _ _)) hp0.le, hwg]
    rfl
  have hb0 : b 0 ≤ 3 ^ p * b 1 := by
    simp only [b]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    refine ENNReal.rpow_le_rpow ?_ hp0.le
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (3 : ℝ) ^ (1 - s) ≤ 3 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
        (by linarith : 1 - s ≤ 1)
    have h2 : (cubeScaleFactor O / 3 ^ 0) ^ (1 - s) ≤
        3 * (cubeScaleFactor O / 3 ^ 1) ^ (1 - s) := by
      rw [hOS, pow_zero, div_one, pow_one, mul_div_cancel_left₀ _ (by norm_num : (3 : ℝ) ≠ 0),
        Real.mul_rpow (by norm_num) hSpos.le]
      gcongr
    rw [← mul_assoc]
    refine mul_le_mul h2 h01 (cubeMeansNorm_nonneg _ _ _ _) ?_
    rw [hOS]
    positivity
  have hsum : ∑' k, b k ≤ 4 ^ p * ∑' k, a k := by
    rw [tsum_eq_zero_add' ENNReal.summable]
    simp only [hb]
    calc b 0 + ∑' k, a k ≤ 3 ^ p * ∑' k, a k + 1 ^ p * ∑' k, a k := by
          rw [ENNReal.one_rpow, one_mul]
          gcongr
          refine hb0.trans (mul_le_mul_right ?_ _)
          rw [hb 0]
          exact ENNReal.le_tsum 0
      _ = (3 ^ p + 1 ^ p) * ∑' k, a k := by rw [add_mul]
      _ ≤ _ := by
          gcongr
          refine (ENNReal.add_rpow_le_rpow_add _ _ hp).trans (le_of_eq ?_)
          norm_num
  rw [overlapOscillation_eq_translate S _ hmeas]
  have hw := h O s p hs hs1 hp w
  rw [hwf] at hw
  refine (ENNReal.rpow_le_rpow hw hp0.le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, negBesovESeminorm, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  refine (mul_le_mul' le_rfl hsum).trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by rw [hOS]; positivity),
    ScalarOverlap.scaleFactor, hOS]
  congr 3
  ring

/-- ABK26, (C.17), on every triadic cube `Q`, for `0 < s ≤ 1`, `1 ≤ p < ∞` and `v ∈ W^{1,p}(Q)`:
`[v]_{B^s_{p,∞}(Q)} ≤ C(d) p s^{-1} [∇v]_{B^{s-1}_{p,p}(Q)}`. -/
theorem exists_overlapBesovSeminorm_top_le_negBesov (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : TriadicCube d) (s p : ℝ), 0 < s → s ≤ 1 → 1 ≤ p →
      ∀ v : W1pFunction (openCubeSet Q) (ENNReal.ofReal p),
        overlapBesovSeminorm Q s (ENNReal.ofReal p) ∞ v ≤
          ENNReal.ofReal (C * p / s) * negBesovESeminorm Q (1 - s) p p v.grad := by
  obtain ⟨C, hC, h⟩ := exists_overlapOscillation_rpow_le d
  refine ⟨C * 3 ^ d, by positivity, fun Q s p hs hs1 hp u ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  have hQ := Gagliardo.cubeScaleFactor_pos' Q
  rw [overlapBesovSeminorm, seqNorm, ite_eq_left rfl]
  refine iSup_le fun j ↦ ?_
  set D := ScalarOverlap.centersAtDepth Q j with hDdef
  have hD : (0 : ℝ) < D.card := Nat.cast_pos.2 (ScalarOverlap.centersAtDepth_card_pos Q j)
  set l := cubeScaleFactor Q / 3 ^ j with hl
  have hl0 : 0 < l := by positivity
  set K := ENNReal.ofReal (C * p / s * l ^ s) with hK
  set Y := ∑' k, ENNReal.ofReal ((cubeScaleFactor Q / 3 ^ k) ^ (1 - s) *
    cubeMeansNorm Q p u.grad k) ^ p with hY
  -- the mean over the overlapping cubes
  have hmean : (D.card : ℝ≥0∞)⁻¹ * ∑ S ∈ D, overlapOscillation S (ENNReal.ofReal p) u ^ p ≤
      K ^ p * (3 ^ d * Y) := by
    have h1 : ∀ S ∈ D, overlapOscillation S (ENNReal.ofReal p) u ^ p ≤
        K ^ p * ∑' k, ENNReal.ofReal (overlapTerm S s p u.grad k) := by
      intro S hS
      have h2 := h Q S j hS s p hs hs1 hp u
      rwa [ScalarOverlap.scaleFactor_eq_cubeScaleFactor_div_pow_of_mem_centersAtDepth hS] at h2
    refine (mul_le_mul_right (Finset.sum_le_sum h1) _).trans ?_
    rw [← Finset.mul_sum, mul_left_comm, ← Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable,
      ← ENNReal.tsum_mul_left]
    refine mul_le_mul' le_rfl ?_
    have hterm : ∀ k, (D.card : ℝ≥0∞)⁻¹ * ∑ S ∈ D, ENNReal.ofReal (overlapTerm S s p u.grad k) ≤
        3 ^ d * ENNReal.ofReal ((cubeScaleFactor Q / 3 ^ (j + 1 + k)) ^ (1 - s) *
          cubeMeansNorm Q p u.grad (j + 1 + k)) ^ p := by
      intro k
      set r := (cubeScaleFactor Q / 3 ^ (j + 1 + k)) ^ (1 - s) with hr
      have hr0 : 0 ≤ r := by positivity
      have hS : ∀ S ∈ D, overlapTerm S s p u.grad k =
          r ^ p * overlapMeansNorm S p u.grad k ^ p := by
        intro S hS
        rw [overlapTerm, cubeScaleFactor_eq_div_pow_of_mem_descendantsAtDepth
          (ScalarOverlap.mem_descendantsAtDepth_of_mem_centersAtDepth hS), div_div, ← pow_add,
          Real.mul_rpow hr0 (overlapMeansNorm_nonneg _ _ _ _)]
      have hM := cubeMeansNorm_nonneg Q p u.grad (j + 1 + k)
      have h3 := centersAverage_overlapMeansNorm_rpow_le Q j k hp0 u.grad
      rw [← ENNReal.ofReal_sum_of_nonneg fun S _ ↦ overlapTerm_nonneg _ _ _ _ _,
        Finset.sum_congr rfl hS, ← Finset.mul_sum, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_inv_of_pos hD, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hr0 hM) hp0.le,
        show (3 : ℝ≥0∞) ^ d = ENNReal.ofReal (3 ^ d) by
          rw [ENNReal.ofReal_pow (by norm_num)]; norm_num,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.mul_rpow hr0 hM, mul_left_comm, mul_left_comm ((3 : ℝ) ^ d)]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    refine (ENNReal.tsum_le_tsum hterm).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine mul_le_mul' le_rfl ?_
    exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun k : ℕ ↦ j + 1 + k)
      (fun a b h ↦ by simpa using h)
      fun k ↦ ENNReal.ofReal ((cubeScaleFactor Q / 3 ^ k) ^ (1 - s) *
        cubeMeansNorm Q p u.grad k) ^ p
  have hweight : exactOverlapDepthWeight Q s j = ENNReal.ofReal (l ^ (-s)) := by
    have hle : l = (3 : ℝ) ^ ((exactOverlapSourceDepth Q j : ℤ) : ℝ) := by
      rw [hl, Real.rpow_intCast, exactOverlapSourceDepth, zpow_sub₀ (by norm_num), zpow_natCast]
      rfl
    rw [hle, ← Real.rpow_mul (by norm_num), exactOverlapDepthWeight,
      ← ENNReal.ofReal_rpow_of_pos (by norm_num)]
    norm_num
  have hroot : finsetMeanNorm D (ENNReal.ofReal p)
      (fun S ↦ overlapOscillation S (ENNReal.ofReal p) u) ≤ K * (3 ^ d * Y ^ (1 / p)) := by
    rw [finsetMeanNorm, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
    refine (ENNReal.rpow_le_rpow hmean (by positivity)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_inv_cancel₀ hp0.ne', ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      one_div]
    gcongr
    have h1 : (1 : ℝ≥0∞) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
    exact (ENNReal.rpow_le_rpow_of_exponent_le h1 (inv_le_one_of_one_le₀ hp)).trans_eq
      (ENNReal.rpow_one _)
  rw [hweight]
  refine (mul_le_mul_right hroot _).trans (le_of_eq ?_)
  have hY' : negBesovESeminorm Q (1 - s) p p u.grad = Y ^ (1 / p) := rfl
  rw [hY', hK, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show (3 : ℝ≥0∞) ^ d = ENNReal.ofReal (3 ^ d) by
      rw [ENNReal.ofReal_pow (by norm_num)]; norm_num,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [Real.rpow_neg hl0.le]
  field_simp

end AnomalousScaling
