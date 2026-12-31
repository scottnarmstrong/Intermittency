module

public import AnomalousScaling.Ext.Statements.BesovProduct
public import AnomalousScaling.Ext.Statements.NegativeBesov
public import Homogenization.Sobolev.H1.Definitions
import AnomalousScaling.Ext.Statements.GradientEmbedding
import AnomalousScaling.Ext.Statements.OverlapPoincare
import Homogenization.Besov.Negative
import Homogenization.Deterministic.ConstantCoefficientDirichletBesov.OverlapCenters
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.OverlapCoordinateBridge
import Homogenization.Sobolev.Fractional.GagliardoLeBesov
import Homogenization.Sobolev.Fractional.ShellGeometry

/-!
# The product of a solution and the gradient of a test function

Display (C.16) of ABK26 (Lemma C.1), on every triadic cube, with the overlapping cubes of (C.2) on
the left: for `u ∈ H¹(□_m)` and `φ ∈ W^{2,∞}(□_m)`,
`‖(u - (u)) ∇φ‖_{B^s_{2,∞}} ≤ C(d) 3^m ‖∇φ‖_{W^{1,∞}} [∇u]_{B^{s-1}_{2,1}}`.

It is stated for each component `ψ = ∂_i φ`: a function bounded by `A` and Lipschitz with the
constant `B` on the cube, so that `3^m ‖∇φ‖_{W^{1,∞}}` is `A + 3^m B`.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

/-- Minkowski's inequality for a series, for the normalized `ℓ^p` means. -/
theorem finsetMeanNorm_tsum_le {ι : Type*} {D : Finset ι} (hD : D.Nonempty) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (a : ℕ → ι → ℝ≥0∞) :
    finsetMeanNorm D p (fun i ↦ ∑' k, a k i) ≤ ∑' k, finsetMeanNorm D p (a k) := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
  have hfin : ∀ n, finsetMeanNorm D p (fun i ↦ ∑ k ∈ Finset.range n, a k i) ≤
      ∑ k ∈ Finset.range n, finsetMeanNorm D p (a k) := by
    intro n
    induction n with
    | zero => simp [finsetMeanNorm, hp', hpos]
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact (finsetMeanNorm_add_le D hp _ _).trans (add_le_add ih le_rfl)
  have hlim : Filter.Tendsto (fun n ↦ finsetMeanNorm D p fun i ↦ ∑ k ∈ Finset.range n, a k i)
      Filter.atTop (nhds (finsetMeanNorm D p fun i ↦ ∑' k, a k i)) := by
    simp only [finsetMeanNorm, ite_eq_right hp']
    refine (ENNReal.continuous_rpow_const.tendsto _).comp (ENNReal.Tendsto.const_mul
      (tendsto_finsetSum _ fun i _ ↦ (ENNReal.continuous_rpow_const.tendsto _).comp
        (ENNReal.tendsto_nat_tsum fun k ↦ a k i)) (Or.inr ?_))
    exact ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 hD))
  exact le_of_tendsto' hlim fun n ↦ (hfin n).trans (ENNReal.sum_le_tsum _)

private theorem three_pow_eq (d : ℕ) : (3 : ℝ≥0∞) ^ d = ENNReal.ofReal (3 ^ d) := by
  rw [ENNReal.ofReal_pow (by norm_num)]
  norm_num

private theorem rpow_inv_le' (d : ℕ) {p : ℝ} (hp : 1 ≤ p) : ((3 : ℝ≥0∞) ^ d) ^ p⁻¹ ≤ 3 ^ d :=
  (ENNReal.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
    (inv_le_one_of_one_le₀ hp)).trans_eq (ENNReal.rpow_one _)

/-- The mean over the overlapping cubes of the `L^p` norms, `1 ≤ p < ∞`. -/
theorem finsetMeanNorm_eLpNorm_overlap_le (Q : TriadicCube d) (j : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) {v : Vec d → ℝ} (hv : AEStronglyMeasurable v (volume.restrict (cubeSet Q))) :
    finsetMeanNorm (ScalarOverlap.centersAtDepth Q j) p
        (fun S ↦ eLpNorm v p (ScalarOverlap.normalizedCubeMeasure S)) ≤
      3 ^ d * eLpNorm v p (normalizedCubeMeasure Q) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  have hr1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hp' hp
  have hpow : ∀ {μ : Measure (Vec d)}, AEStronglyMeasurable v μ →
      eLpNorm v p μ ^ p.toReal = ∫⁻ x, ‖v x‖ₑ ^ p.toReal ∂μ := by
    intro μ hμ
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp' hμ, one_div, ENNReal.rpow_inv_rpow hr.ne']
  have hS : ∀ S ∈ ScalarOverlap.centersAtDepth Q j,
      AEStronglyMeasurable v (volume.restrict (ScalarOverlap.cubeSet S)) := fun S hS ↦
    hv.mono_measure (Measure.restrict_mono
      (ScalarOverlap.cubeSet_subset_cubeSet_of_mem_centersAtDepth hS) le_rfl)
  have hQ : AEStronglyMeasurable v (normalizedCubeMeasure Q) := hv.smul_measure _
  have h := overlapCentersAtDepth_average_lintegral_normalizedOverlapCubeMeasure_le Q j
    (f := fun x ↦ ‖v x‖ₑ ^ p.toReal) (hv.enorm.pow_const _) (by
      intro S hS'
      rw [← ScalarOverlap.centersAtDepth_eq_overlapCentersAtDepth] at hS'
      rw [← ScalarOverlap.cubeSet_eq_overlapCubeSet]
      exact (hS S hS').enorm.pow_const _)
  simp only [← ScalarOverlap.centersAtDepth_eq_overlapCentersAtDepth,
    ← ScalarOverlap.normalizedCubeMeasure_eq_normalizedOverlapCubeMeasure] at h
  have hpow' : ∀ S ∈ ScalarOverlap.centersAtDepth Q j,
      eLpNorm v p (ScalarOverlap.normalizedCubeMeasure S) ^ p.toReal =
        ∫⁻ x, ‖v x‖ₑ ^ p.toReal ∂ScalarOverlap.normalizedCubeMeasure S := fun S hS' ↦
    hpow ((hS S hS').smul_measure _)
  rw [finsetMeanNorm, ite_eq_right hp', Finset.sum_congr rfl hpow']
  refine (ENNReal.rpow_le_rpow h (inv_nonneg.2 hr.le)).trans ?_
  rw [← hpow hQ, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr.le), ENNReal.rpow_rpow_inv hr.ne']
  exact mul_le_mul' (rpow_inv_le' d hr1) le_rfl

/-- The weight of the scale `ℓ = 3^{m-j}` in the seminorm (C.2) is `ℓ^{-s}`. -/
theorem exactOverlapDepthWeight_eq (Q : TriadicCube d) (s : ℝ) (j : ℕ) :
    exactOverlapDepthWeight Q s j = ENNReal.ofReal ((cubeScaleFactor Q / 3 ^ j) ^ (-s)) := by
  have hle : cubeScaleFactor Q / 3 ^ j = (3 : ℝ) ^ ((exactOverlapSourceDepth Q j : ℤ) : ℝ) := by
    rw [Real.rpow_intCast, exactOverlapSourceDepth, zpow_sub₀ (by norm_num), zpow_natCast]
    rfl
  rw [hle, ← Real.rpow_mul (by norm_num), exactOverlapDepthWeight,
    ← ENNReal.ofReal_rpow_of_pos (by norm_num)]
  norm_num

/-- The means over the overlapping cubes of the oscillations of `u`. -/
private theorem exists_finsetMeanNorm_oscillation_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : TriadicCube d) (j : ℕ) (s : ℝ), 0 < s →
      ∀ u : H1Function (openCubeSet Q),
        finsetMeanNorm (ScalarOverlap.centersAtDepth Q j) 2
            (fun S ↦ overlapOscillation S 2 fun x ↦ u x) ≤
          ENNReal.ofReal (C * (cubeScaleFactor Q / 3 ^ j) ^ s) *
            negBesovESeminorm Q (1 - s) 2 1 u.grad := by
  obtain ⟨C, hC, h⟩ := exists_overlapOscillation_le d
  refine ⟨C * 2 * 3 ^ d, by positivity, fun Q j s hs u ↦ ?_⟩
  have hQ := Gagliardo.cubeScaleFactor_pos' Q
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  set D := ScalarOverlap.centersAtDepth Q j with hDdef
  have hDne : D.Nonempty := ScalarOverlap.centersAtDepth_nonempty Q j
  have hD : (0 : ℝ) < D.card := Nat.cast_pos.2 (Finset.card_pos.2 hDne)
  set l := cubeScaleFactor Q / 3 ^ j with hl
  have hl0 : 0 < l := by positivity
  set a : ℕ → TriadicCube d → ℝ≥0∞ := fun k S ↦
    ENNReal.ofReal (cubeScaleFactor S / 3 ^ k * overlapMeansNorm S 2 u.grad k)
  have h1 : ∀ S ∈ D, overlapOscillation S 2 (fun x ↦ u x) ≤
      ENNReal.ofReal (C * 2) * ∑' k, a k S := fun S hS ↦ by
    have := h Q S j hS u 2 le_rfl
    rwa [h2] at this
  refine (finsetMeanNorm_mono 2 h1).trans ?_
  rw [finsetMeanNorm_const_mul D two_ne_zero]
  refine (mul_le_mul_right (finsetMeanNorm_tsum_le hDne (by norm_num) ENNReal.ofNat_ne_top a)
    _).trans ?_
  have hterm : ∀ k, finsetMeanNorm D 2 (a k) ≤ ENNReal.ofReal (3 ^ d * l ^ s) *
      ENNReal.ofReal ((cubeScaleFactor Q / 3 ^ (j + 1 + k)) ^ (1 - s) *
        cubeMeansNorm Q 2 u.grad (j + 1 + k)) := by
    intro k
    set r := cubeScaleFactor Q / 3 ^ (j + 1 + k) with hr
    have hr0 : 0 < r := by positivity
    set M := cubeMeansNorm Q 2 u.grad (j + 1 + k)
    have hM : 0 ≤ M := cubeMeansNorm_nonneg _ _ _ _
    have ha : ∀ S ∈ D,
        a k S = ENNReal.ofReal r * ENNReal.ofReal (overlapMeansNorm S 2 u.grad k) := by
      intro S hS
      simp only [a]
      rw [cubeScaleFactor_eq_div_pow_of_mem_descendantsAtDepth
        (ScalarOverlap.mem_descendantsAtDepth_of_mem_centersAtDepth hS), div_div, ← pow_add,
        ENNReal.ofReal_mul hr0.le]
    refine (finsetMeanNorm_mono 2 fun S hS ↦ (ha S hS).le).trans ?_
    rw [finsetMeanNorm_const_mul D two_ne_zero]
    have hmean : finsetMeanNorm D 2 (fun S ↦ ENNReal.ofReal (overlapMeansNorm S 2 u.grad k)) ≤
        3 ^ d * ENNReal.ofReal M := by
      rw [finsetMeanNorm, ite_eq_right ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
      have h3 := centersAverage_overlapMeansNorm_rpow_le Q j k (p := 2) two_pos u.grad
      have h4 : (D.card : ℝ≥0∞)⁻¹ * ∑ S ∈ D,
          ENNReal.ofReal (overlapMeansNorm S 2 u.grad k) ^ (2 : ℝ) ≤
          3 ^ d * ENNReal.ofReal M ^ (2 : ℝ) := by
        have h5 : ∀ S ∈ D, ENNReal.ofReal (overlapMeansNorm S 2 u.grad k) ^ (2 : ℝ) =
            ENNReal.ofReal (overlapMeansNorm S 2 u.grad k ^ (2 : ℝ)) := fun S _ ↦
          ENNReal.ofReal_rpow_of_nonneg (overlapMeansNorm_nonneg _ _ _ _) two_pos.le
        rw [Finset.sum_congr rfl h5, ← ENNReal.ofReal_sum_of_nonneg fun S _ ↦
          Real.rpow_nonneg (overlapMeansNorm_nonneg _ _ _ _) _, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_inv_of_pos hD, ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_rpow_of_nonneg hM two_pos.le, three_pow_eq,
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal h3
      refine (ENNReal.rpow_le_rpow h4 (by norm_num)).trans ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_rpow_inv (by norm_num)]
      exact mul_le_mul' (rpow_inv_le' d one_le_two) le_rfl
    refine (mul_le_mul_right hmean _).trans ?_
    rw [three_pow_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrl : r ≤ l := div_le_div_of_nonneg_left hQ.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
    have hsplit : r = r ^ s * r ^ (1 - s) := by
      rw [← Real.rpow_add hr0, add_sub_cancel, Real.rpow_one]
    calc r * (3 ^ d * M) = 3 ^ d * r ^ s * (r ^ (1 - s) * M) := by
          conv_lhs => rw [hsplit]
          ring
      _ ≤ 3 ^ d * l ^ s * (r ^ (1 - s) * M) := by gcongr
  refine (mul_le_mul_right (ENNReal.tsum_le_tsum hterm) _).trans ?_
  rw [ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    negBesovESeminorm_one, show C * 2 * (3 ^ d * l ^ s) = C * 2 * 3 ^ d * l ^ s by ring]
  refine mul_le_mul' le_rfl ?_
  exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun k : ℕ ↦ j + 1 + k)
    (fun a b h ↦ by simpa using h)
    fun k ↦ ENNReal.ofReal ((cubeScaleFactor Q / 3 ^ k) ^ (1 - s) * cubeMeansNorm Q 2 u.grad k)

/-- ABK26, (C.16), on every triadic cube `Q`, for `0 < s < 1`, `u ∈ H¹(Q)` and one component `ψ` of
the gradient of a function in `W^{2,∞}(Q)`: if `|ψ| ≤ A` and `ψ` is Lipschitz on `Q` with the
constant `B`, then the full norm `[·]_{B^s_{2,∞}(Q)} + 3^{-sm} |(·)_Q|` of `(u - (u)_Q) ψ` is at most
`C(d) (A + 3^m B) [∇u]_{B^{s-1}_{2,1}(Q)}`. -/
theorem exists_overlapBesovNorm_fluctuation_mul_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : TriadicCube d) (s : ℝ), 0 < s → s < 1 →
      ∀ (u : H1Function (openCubeSet Q)) (ψ : Vec d → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
        (∀ x ∈ cubeSet Q, |ψ x| ≤ A) →
        (∀ x ∈ cubeSet Q, ∀ y ∈ cubeSet Q, |ψ x - ψ y| ≤ B * dist x y) →
        overlapBesovSeminorm Q s 2 ∞ (fun x ↦ ψ x * cubeFluctuation Q (fun x ↦ u x) x) +
            ENNReal.ofReal (cubeScaleFactor Q ^ (-s) *
              |cubeAverage Q fun x ↦ ψ x * cubeFluctuation Q (fun x ↦ u x) x|) ≤
          ENNReal.ofReal (C * (A + cubeScaleFactor Q * B)) *
            negBesovESeminorm Q (1 - s) 2 1 u.grad := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_finsetMeanNorm_oscillation_le d
  obtain ⟨C₂, hC₂, h₂⟩ := exists_eLpNorm_fluctuation_le_negBesov_one d
  refine ⟨2 * C₁ + 4 * 3 ^ d * C₂, by positivity, fun Q s hs hs1 u ψ A B hA hB hψ hψL ↦ ?_⟩
  have hQ := Gagliardo.cubeScaleFactor_pos' Q
  set L := cubeScaleFactor Q with hL
  set N := negBesovESeminorm Q (1 - s) 2 1 u.grad with hN
  set v := cubeFluctuation Q fun x ↦ u x with hv
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have hu : IntegrableOn (fun x ↦ u x) (cubeSet Q) := by
    have : IsFiniteMeasure (volume.restrict (openCubeSet Q)) := by
      rw [← volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
      exact isFiniteMeasure_restrict.2 (volume_cubeSet_lt_top Q).ne
    rw [IntegrableOn, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    exact u.memL2.integrable (by norm_num)
  have hvi : IntegrableOn v (cubeSet Q) :=
    hu.sub (integrableOn_const (volume_cubeSet_lt_top Q).ne)
  -- the `L²` norm of the fluctuation
  have hV : eLpNorm v 2 (normalizedCubeMeasure Q) ≤ ENNReal.ofReal (2 * C₂ * L ^ s) * N := by
    have h3 := h₂ Q u 2 le_rfl
    rw [h2] at h3
    refine h3.trans ((mul_le_mul_right (negBesovESeminorm_one_le (s := 1 - s) (p := 2) (by linarith)
      two_pos two_pos (by rw [sub_self, mul_zero]; linarith) Q u.grad) _).trans (le_of_eq ?_))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), sub_sub_cancel, mul_comm C₂]
  have hψm : AEStronglyMeasurable ψ (volume.restrict (cubeSet Q)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_cubeSet Q)
    exact (LipschitzOnWith.of_dist_le_mul (K := ⟨B, hB⟩) fun x hx y hy ↦ hψL x hx y hy).continuousOn
  have hψi : IntegrableOn ψ (cubeSet Q) := by
    have : IsFiniteMeasure (volume.restrict (cubeSet Q)) :=
      isFiniteMeasure_restrict.2 (volume_cubeSet_lt_top Q).ne
    exact Integrable.of_bound hψm A (ae_restrict_of_forall_mem (measurableSet_cubeSet Q) hψ)
  -- the seminorm
  have hsemi : overlapBesovSeminorm Q s 2 ∞ (fun x ↦ ψ x * v x) ≤
      ENNReal.ofReal (2 * C₁ * A + 2 * 3 ^ d * C₂ * (L * B)) * N := by
    rw [overlapBesovSeminorm, seqNorm, ite_eq_left rfl]
    refine iSup_le fun j ↦ ?_
    set D := ScalarOverlap.centersAtDepth Q j
    set l := L / 3 ^ j with hl
    have hl0 : 0 < l := by positivity
    have hlL : l ≤ L := div_le_self hQ.le (one_le_pow₀ (by norm_num))
    have hS : ∀ S ∈ D, overlapOscillation S 2 (fun x ↦ ψ x * v x) ≤
        ENNReal.ofReal (2 * A) * overlapOscillation S 2 (fun x ↦ u x) +
          ENNReal.ofReal (B * l) * eLpNorm v 2 (ScalarOverlap.normalizedCubeMeasure S) := by
      intro S hS
      have hsub := ScalarOverlap.cubeSet_subset_cubeSet_of_mem_centersAtDepth hS
      have : IsProbabilityMeasure (ScalarOverlap.normalizedCubeMeasure S) :=
        ⟨ScalarOverlap.normalizedCubeMeasure_apply_univ S⟩
      have hInt : ∀ {f : Vec d → ℝ}, IntegrableOn f (cubeSet Q) →
          Integrable f (ScalarOverlap.normalizedCubeMeasure S) := fun hf ↦
        Integrable.smul_measure (hf.mono_set hsub) ENNReal.ofReal_ne_top
      have hmem : ∀ᵐ x ∂ScalarOverlap.normalizedCubeMeasure S, x ∈ ScalarOverlap.cubeSet S :=
        Measure.ae_smul_measure (ae_restrict_mem (ScalarOverlap.measurableSet_cubeSet S)) _
      have h3 := overlapOscillation_mul_le S (p := 2) (r := ∞) (t := 2) (ξ := 2) (by norm_num)
        (by norm_num) (hInt hψi) (hInt hvi)
      refine h3.trans ?_
      have hosc : overlapOscillation S 2 v = overlapOscillation S 2 fun x ↦ u x := by
        rw [overlapOscillation, overlapOscillation]
        refine congrArg (fun f ↦ eLpNorm f 2 _) (funext fun x ↦ ?_)
        simp only [hv, cubeFluctuation]
        rw [integral_sub (hInt hu) (integrable_const _), integral_const, probReal_univ, one_smul]
        ring
      have hsup : eLpNorm ψ ∞ (ScalarOverlap.normalizedCubeMeasure S) ≤ ENNReal.ofReal A := by
        rw [eLpNorm_exponent_top (hInt hψi).1]
        refine eLpNormEssSup_le_of_ae_bound ?_
        filter_upwards [hmem] with x hx using hψ x (hsub hx)
      have hlip : overlapOscillation S 2 ψ ≤ ENNReal.ofReal (B * l) := by
        have hb : ∀ᵐ x ∂ScalarOverlap.normalizedCubeMeasure S,
            ‖ψ x - ∫ y, ψ y ∂ScalarOverlap.normalizedCubeMeasure S‖ ≤ B * l := by
          filter_upwards [hmem] with x hx
          have h4 : ψ x - ∫ y, ψ y ∂ScalarOverlap.normalizedCubeMeasure S =
              ∫ y, (ψ x - ψ y) ∂ScalarOverlap.normalizedCubeMeasure S := by
            rw [integral_sub (integrable_const _) (hInt hψi), integral_const, probReal_univ,
              one_smul]
          rw [h4]
          refine (norm_integral_le_of_norm_le_const (C := B * l) ?_).trans_eq (by simp)
          filter_upwards [hmem] with y hy
          refine (hψL x (hsub hx) y (hsub hy)).trans ?_
          gcongr
          refine (dist_pi_le_iff hl0.le).2 fun i ↦ ?_
          have hSl := ScalarOverlap.scaleFactor_eq_cubeScaleFactor_div_pow_of_mem_centersAtDepth hS
          rw [ScalarOverlap.scaleFactor] at hSl
          obtain ⟨h5, h6⟩ := hx i
          obtain ⟨h7, h8⟩ := hy i
          rw [Real.dist_eq, abs_le, hl, hL, ← hSl]
          constructor <;> linarith
        have hm : AEStronglyMeasurable
            (fun x ↦ ψ x - ∫ y, ψ y ∂ScalarOverlap.normalizedCubeMeasure S)
            (ScalarOverlap.normalizedCubeMeasure S) := (hInt hψi).1.sub aestronglyMeasurable_const
        refine (eLpNorm_le_of_ae_bound hm hb).trans (le_of_eq ?_)
        simp
      rw [hosc, ENNReal.ofReal_mul two_pos.le, h2, mul_assoc,
        mul_comm (eLpNorm v 2 (ScalarOverlap.normalizedCubeMeasure S))]
      gcongr
    have hls : l ^ (-s) * l ^ s = 1 := by
      rw [← Real.rpow_add hl0, neg_add_cancel, Real.rpow_zero]
    have hlL' : l ^ (-s) * (l * L ^ s) ≤ L := by
      have h5 : l ^ (-s) * l = l ^ (1 - s) := by
        rw [← Real.rpow_add_one hl0.ne']
        congr 1
        ring
      calc l ^ (-s) * (l * L ^ s) = l ^ (1 - s) * L ^ s := by rw [← mul_assoc, h5]
        _ ≤ L ^ (1 - s) * L ^ s := by gcongr
        _ = L := by rw [← Real.rpow_add hQ, sub_add_cancel, Real.rpow_one]
    calc exactOverlapDepthWeight Q s j *
          finsetMeanNorm D 2 (fun S ↦ overlapOscillation S 2 fun x ↦ ψ x * v x)
        ≤ ENNReal.ofReal (l ^ (-s)) * (ENNReal.ofReal (2 * A) *
            (ENNReal.ofReal (C₁ * l ^ s) * N) + ENNReal.ofReal (B * l) *
              (3 ^ d * (ENNReal.ofReal (2 * C₂ * L ^ s) * N))) := by
          rw [exactOverlapDepthWeight_eq]
          refine mul_le_mul_right ((finsetMeanNorm_mono 2 hS).trans
            ((finsetMeanNorm_add_le D (by norm_num) _ _).trans ?_)) _
          rw [finsetMeanNorm_const_mul D two_ne_zero, finsetMeanNorm_const_mul D two_ne_zero]
          refine add_le_add (mul_le_mul_right (h₁ Q j s hs u) _) (mul_le_mul_right ?_ _)
          exact (finsetMeanNorm_eLpNorm_overlap_le Q j (by norm_num) ENNReal.ofNat_ne_top hvi.1).trans
            (mul_le_mul_right hV _)
      _ = ENNReal.ofReal (l ^ (-s) * (2 * A * (C₁ * l ^ s)) +
            l ^ (-s) * (B * l * (3 ^ d * (2 * C₂ * L ^ s)))) * N := by
          rw [three_pow_eq, ← mul_assoc (ENNReal.ofReal (2 * A)),
            ← mul_assoc (ENNReal.ofReal (3 ^ d)),
            ← mul_assoc (ENNReal.ofReal (B * l)), ← add_mul, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
              (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_add]
      _ ≤ _ := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_)) le_rfl
          · refine le_of_eq ?_
            calc l ^ (-s) * (2 * A * (C₁ * l ^ s)) = 2 * C₁ * A * (l ^ (-s) * l ^ s) := by ring
              _ = _ := by rw [hls, mul_one]
          · calc l ^ (-s) * (B * l * (3 ^ d * (2 * C₂ * L ^ s)))
                = 2 * 3 ^ d * C₂ * B * (l ^ (-s) * (l * L ^ s)) := by ring
              _ ≤ 2 * 3 ^ d * C₂ * B * L := by gcongr
              _ = _ := by ring
  -- the mean
  have hmean : ENNReal.ofReal (L ^ (-s) * |cubeAverage Q fun x ↦ ψ x * v x|) ≤
      ENNReal.ofReal (2 * C₂ * A) * N := by
    have : IsProbabilityMeasure (normalizedCubeMeasure Q) := ⟨normalizedCubeMeasure_apply_univ Q⟩
    have hvm : AEStronglyMeasurable v (normalizedCubeMeasure Q) := hvi.1.smul_measure _
    have hmem : ∀ᵐ x ∂normalizedCubeMeasure Q, x ∈ cubeSet Q :=
      Measure.ae_smul_measure (ae_restrict_mem (measurableSet_cubeSet Q)) _
    have h3 : ENNReal.ofReal |cubeAverage Q fun x ↦ ψ x * v x| ≤
        ENNReal.ofReal A * eLpNorm v 2 (normalizedCubeMeasure Q) := by
      rw [cubeAverage_eq_integral_normalizedCubeMeasure, ← Real.enorm_eq_ofReal_abs]
      calc ‖∫ x, ψ x * v x ∂normalizedCubeMeasure Q‖ₑ
          ≤ ∫⁻ x, ‖ψ x * v x‖ₑ ∂normalizedCubeMeasure Q := enorm_integral_le_lintegral_enorm _
        _ ≤ ∫⁻ x, ENNReal.ofReal A * ‖v x‖ₑ ∂normalizedCubeMeasure Q := by
            refine lintegral_mono_ae ?_
            filter_upwards [hmem] with x hx
            rw [enorm_mul, Real.enorm_eq_ofReal_abs]
            gcongr
            exact hψ x hx
        _ = ENNReal.ofReal A * eLpNorm v 1 (normalizedCubeMeasure Q) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, eLpNorm_one_eq_lintegral_enorm hvm]
        _ ≤ _ := by
            gcongr
            exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
    rw [ENNReal.ofReal_mul (by positivity)]
    refine (mul_le_mul_right (h3.trans (mul_le_mul_right hV _)) _).trans (le_of_eq ?_)
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    calc L ^ (-s) * A * (2 * C₂ * L ^ s) = 2 * C₂ * A * (L ^ (-s) * L ^ s) := by ring
      _ = _ := by rw [← Real.rpow_add hQ, neg_add_cancel, Real.rpow_zero, mul_one]
  refine (add_le_add hsemi hmean).trans ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  gcongr
  have h1 : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
  have h3 : 2 * C₂ * A ≤ 4 * 3 ^ d * C₂ * A := by
    have : 0 ≤ C₂ * A := by positivity
    nlinarith
  have h4 : 0 ≤ 2 * C₁ * (L * B) := by positivity
  have h5 : 0 ≤ 3 ^ d * C₂ * (L * B) := by positivity
  linarith

end AnomalousScaling
