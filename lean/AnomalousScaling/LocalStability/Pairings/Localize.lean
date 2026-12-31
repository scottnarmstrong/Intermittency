module

public import AnomalousScaling.LocalStability.Defs.Quantities
public import Algsuperdiff.Section3.Cutoff.Limit
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
import AnomalousScaling.LocalStability.Pairings.Energy
import AnomalousScaling.LocalStability.Whitney.PartitionOfUnity
import AnomalousScaling.LocalStability.Whitney.Geometry
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry

/-!
# Localization to the Whitney cubes and the sum over them

Step 3 of AZ Lemma `l.loc.pairings` (`sections/12-local-stability.tex:292-296`):

* `exists_pairings_partition`: `|∫_{N_δ} F| ≤ ∑_Q |∫ χ_Q F|`, since `∑_Q χ_Q = 1_{N_δ}`;
* `pairings_cutoff_holder`: `⟨χ_Q ∇φ⟩_{9Q} ≤ C ⟨∇φ⟩_{3Q}`;
* `pairings_tsum_le_sqrt_mul_sqrt`: the Cauchy-Schwarz inequality over `Q`;
* the quantities of the cubes: `ε_far²`, `𝔐[x; F]` and `𝔐^δ` as sums of real terms.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open AnomalousScaling.LocalStability.Whitney
open scoped ENNReal

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

/-- The partition of unity of Lemma `l.loc.partition` (f), with the two properties used here:
`|∫_{N_δ} F| ≤ ∑_Q |∫ χ_Q F|`, and `χ_Q` is `C 3^{-l_Q}`-Lipschitz. -/
theorem exists_pairings_partition (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : Set (Vec d)) (L : ℤ),
      ∃ χ : whitneyCubes W L → Vec d → ℝ,
        (∀ Q x, 0 ≤ χ Q x ∧ χ Q x ≤ 1) ∧
        (∀ Q : whitneyCubes W L, ∀ x ∉ dilatedCube 3 Q.1, χ Q x = 0) ∧
        (∀ (Q : whitneyCubes W L) x y,
          |χ Q x - χ Q y| ≤ C * (3 : ℝ) ^ (-Q.1.scale) * vecNorm (x - y)) ∧
        ∀ F : Vec d → ℝ, IntegrableOn F (patch W L) →
          ENNReal.ofReal |∫ x in patch W L, F x| ≤
            ∑' Q : whitneyCubes W L, ENNReal.ofReal |∫ x, χ Q x * F x| := by
  obtain ⟨C, hC⟩ := whitney_partition_f d
  refine ⟨max C 0, le_max_right _ _, fun W L ↦ ?_⟩
  obtain ⟨χ, hχ, hsum⟩ := hC W L
  have h01 : ∀ Q x, 0 ≤ χ Q x ∧ χ Q x ≤ 1 := fun Q x ↦
    ⟨((hχ Q).2.2.2 x).1, ((hχ Q).2.2.2 x).2.1⟩
  have hsupp : ∀ (Q : {Q // Q ∈ whitneyCubes W L}) x, x ∉ dilatedCube 3 Q.1 → χ Q x = 0 :=
    fun Q x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx ((hχ Q).2.2.1 h)
  refine ⟨χ, h01, hsupp, fun Q x y ↦ ?_, fun F hF ↦ ?_⟩
  · set f : EuclideanSpace ℝ (Fin d) → ℝ := χ Q ∘ WithLp.ofLp with hf
    have hdiff : Differentiable ℝ f :=
      ((hχ Q).1.differentiable (by simp)).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).differentiable
    have hbound : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
        ‖fderiv ℝ f z‖ ≤ max C 0 * (3 : ℝ) ^ (-Q.1.scale) := by
      intro z _
      have h := ((hχ Q).2.2.2 (WithLp.ofLp z)).2.2
      rw [WithLp.toLp_ofLp, ← hf, gradient, LinearIsometryEquiv.norm_map] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (zpow_nonneg zero_le_three _))
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z) hbound
      (Set.mem_univ (WithLp.toLp 2 y)) (Set.mem_univ (WithLp.toLp 2 x))
    rw [← WithLp.toLp_sub, Real.norm_eq_abs] at h
    exact h
  · set N := patch W L with hN
    have hNm : MeasurableSet N := by
      have hcont : Continuous (patchRadius W L) :=
        continuous_const.sub (continuous_const.mul
          ((Metric.continuous_infDist_pt _).comp (PiLp.continuous_toLp 2 _)))
      exact (isOpen_lt continuous_const hcont).measurableSet
    set G : Vec d → ℝ := N.indicator F with hG
    have hGi : Integrable G := hF.integrable_indicator hNm
    have hsubN : ∀ Q : {Q // Q ∈ whitneyCubes W L}, dilatedCube 3 Q.1 ⊆ N := fun Q ↦
      (dilatedCube_mono Q.1 (by norm_num)).trans (whitney_partition_b Q.2).2.2.2.2
    have hχG : ∀ Q x, χ Q x * F x = χ Q x * G x := fun Q x ↦ by
      by_cases hx : x ∈ dilatedCube 3 Q.1
      · rw [hG, Set.indicator_of_mem (hsubN Q hx)]
      · rw [hsupp Q x hx, zero_mul, zero_mul]
    have hmeas : ∀ Q, AEStronglyMeasurable (fun x ↦ χ Q x * G x) volume := fun Q ↦
      (hχ Q).1.continuous.aestronglyMeasurable.mul hGi.aestronglyMeasurable
    have hpt : ∀ x, HasSum (fun Q ↦ χ Q x * G x) (G x) := fun x ↦ by
      have h := (hsum x).mul_right (G x)
      have he : N.indicator (fun _ ↦ (1 : ℝ)) x * G x = G x := by
        by_cases hx : x ∈ N
        · rw [Set.indicator_of_mem hx, one_mul]
        · rw [hG, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
      rwa [he] at h
    have henorm : ∀ x, ∑' Q, ‖χ Q x * G x‖ₑ ≤ ‖G x‖ₑ := by
      intro x
      have h1 : ∀ Q, ‖χ Q x * G x‖ₑ = ENNReal.ofReal (χ Q x) * ‖G x‖ₑ := fun Q ↦ by
        rw [enorm_mul, Real.enorm_of_nonneg (h01 Q x).1]
      simp only [h1]
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun Q ↦ (h01 Q x).1)
        (hsum x).summable, (hsum x).tsum_eq]
      refine mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 ?_)
      exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x
    have hfin : ∑' Q, ∫⁻ x, ‖χ Q x * G x‖ₑ ≠ ∞ := by
      rw [← lintegral_tsum fun Q ↦ (hmeas Q).enorm]
      exact ((lintegral_mono henorm).trans_lt hGi.2).ne
    have hI : ∫ x in N, F x = ∑' Q, ∫ x, χ Q x * F x := by
      rw [← integral_indicator hNm, ← hG]
      simp only [hχG]
      rw [← integral_tsum hmeas hfin]
      exact integral_congr_ae (ae_of_all _ fun x ↦ (hpt x).tsum_eq.symm)
    rw [hI, ← Real.enorm_eq_ofReal_abs]
    refine (enorm_tsum_le_tsum_enorm).trans_eq (tsum_congr fun Q ↦ ?_)
    rw [Real.enorm_eq_ofReal_abs]

/-- `⟨χ h⟩_{9Q} ≤ C ⟨h⟩_{3Q}`: for `|h| ≤ R` with `[h]_{C^{0,1/2}} ≤ R 3^{-l/2}` on `3Q` and a
cutoff `χ` of `3Q`, the field `χ h` satisfies the bounds on `9Q` with `R` and `C R 3^{-l/2}`. -/
theorem pairings_cutoff_holder {Q : TriadicCube d} {χ : Vec d → ℝ} {h : Vec d → Vec d}
    {Cχ R : ℝ} (hCχ : 0 ≤ Cχ) (hR : 0 ≤ R) (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hsupp : ∀ x ∉ dilatedCube 3 Q, χ x = 0)
    (hlip : ∀ x y, |χ x - χ y| ≤ Cχ * (3 : ℝ) ^ (-Q.scale) * vecNorm (x - y))
    (hb : ∀ x ∈ dilatedCube 3 Q, vecNorm (h x) ≤ R)
    (hh : ∀ x ∈ dilatedCube 3 Q, ∀ y ∈ dilatedCube 3 Q,
      vecNorm (h x - h y) ≤ R / Real.sqrt ((3 : ℝ) ^ Q.scale) * vecNorm (x - y) ^ (1 / 2 : ℝ)) :
    (∀ x, vecNorm (χ x • h x) ≤ R) ∧
      ∀ x ∈ cube (cubeCenter Q) (Q.scale + 2), ∀ y ∈ cube (cubeCenter Q) (Q.scale + 2),
        vecNorm (χ x • h x - χ y • h y) ≤
          (1 + Cχ * Real.sqrt (9 * d)) * R / Real.sqrt ((3 : ℝ) ^ Q.scale) *
            vecNorm (x - y) ^ (1 / 2 : ℝ) := by
  have hsmul : ∀ (c : ℝ) (v : Vec d), vecNorm (c • v) = |c| * vecNorm v := fun c v ↦ by
    unfold Homogenization.Book.Ch02.vecNorm
    rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
  have hbound : ∀ x, vecNorm (χ x • h x) ≤ R := by
    intro x
    by_cases hx : x ∈ dilatedCube 3 Q
    · rw [hsmul, abs_of_nonneg (h01 x).1]
      exact (mul_le_of_le_one_left (vecNorm_nonneg _) (h01 x).2).trans (hb x hx)
    · rw [hsupp x hx, zero_smul]
      simpa [Homogenization.Book.Ch02.vecNorm] using hR
  refine ⟨hbound, fun x hx y hy ↦ ?_⟩
  set l := Q.scale with hl
  have h3 : (0 : ℝ) < (3 : ℝ) ^ l := zpow_pos three_pos _
  set s := Real.sqrt ((3 : ℝ) ^ l) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 h3
  set v := vecNorm (x - y) with hv
  have hv0 : 0 ≤ v := vecNorm_nonneg _
  have hsv : v ^ (1 / 2 : ℝ) = Real.sqrt v := (Real.sqrt_eq_rpow v).symm
  rw [hsv]
  -- `|x - y| ≤ 9 d 3^l` on `9Q`
  have hdiam : v ≤ 9 * d * (3 : ℝ) ^ l := by
    have h9 : cube (cubeCenter Q) (l + 2) = Metric.ball (cubeCenter Q) (9 * (3 : ℝ) ^ l / 2) := by
      have h := dilatedCube_zpow_eq_cube Q 2
      rw [← hl] at h
      rw [← h, dilatedCube, cubeRadius, cubeScaleFactor, ← hl,
        show (3 : ℝ) ^ (2 : ℤ) = 9 by norm_num]
      congr 1
      ring
    rw [h9, Metric.mem_ball] at hx hy
    have hdist : ‖x - y‖ ≤ 9 * (3 : ℝ) ^ l := by
      rw [← dist_eq_norm]
      have h := dist_triangle_right x y (cubeCenter Q)
      linarith only [h, hx, hy]
    have he : v ≤ d * ‖x - y‖ := by
      refine le_trans (le_of_eq ?_) (euclideanNorm_le_dimension_mul_norm (x - y))
      rw [euclideanNorm_eq_norm_ofVec]
      rfl
    refine he.trans ((mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg _)).trans_eq ?_)
    ring
  have hlin : (3 : ℝ) ^ (-l) * v ≤ Real.sqrt (9 * d) * Real.sqrt v / s := by
    have h1 : Real.sqrt v ≤ Real.sqrt (9 * d) * s := by
      rw [hs, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hdiam
    have h2 : v ≤ Real.sqrt (9 * d) * s * Real.sqrt v := by
      calc v = Real.sqrt v * Real.sqrt v := (Real.mul_self_sqrt hv0).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    have h3' : (3 : ℝ) ^ (-l) = (s * s)⁻¹ := by
      rw [hs, Real.mul_self_sqrt h3.le, zpow_neg]
    rw [h3', inv_mul_le_iff₀ (mul_pos hs0 hs0)]
    refine h2.trans_eq ?_
    field_simp
  have hχv : |χ x - χ y| ≤ Cχ * Real.sqrt (9 * d) * Real.sqrt v / s := by
    refine (hlip x y).trans ?_
    rw [← hv, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hlin hCχ).trans_eq ?_
    ring
  have htri : ∀ a b : Vec d, vecNorm (a + b) ≤ vecNorm a + vecNorm b := fun a b ↦ by
    unfold Homogenization.Book.Ch02.vecNorm
    rw [WithLp.toLp_add]
    exact norm_add_le _ _
  have htarget : 0 ≤ (1 + Cχ * Real.sqrt (9 * d)) * R / s * Real.sqrt v := by positivity
  -- one point in `3Q`
  have hone : ∀ a b : Vec d, a ∈ dilatedCube 3 Q → b ∉ dilatedCube 3 Q →
      |χ a - χ b| ≤ Cχ * Real.sqrt (9 * d) * Real.sqrt v / s →
      vecNorm (χ a • h a) ≤ (1 + Cχ * Real.sqrt (9 * d)) * R / s * Real.sqrt v := by
    intro a b ha hb' hab
    rw [hsupp b hb', sub_zero] at hab
    rw [hsmul]
    refine (mul_le_mul hab (hb a ha) (vecNorm_nonneg _) (by positivity)).trans ?_
    have h0 : 0 ≤ R / s * Real.sqrt v := by positivity
    have heq : (1 + Cχ * Real.sqrt (9 * d)) * R / s * Real.sqrt v =
        Cχ * Real.sqrt (9 * d) * Real.sqrt v / s * R + R / s * Real.sqrt v := by ring
    rw [heq]
    exact le_add_of_nonneg_right h0
  by_cases hx3 : x ∈ dilatedCube 3 Q
  · by_cases hy3 : y ∈ dilatedCube 3 Q
    · have hsplit : χ x • h x - χ y • h y = χ x • (h x - h y) + (χ x - χ y) • h y := by
        rw [smul_sub, sub_smul]
        abel
      rw [hsplit]
      refine (htri _ _).trans ?_
      have h1 : vecNorm (χ x • (h x - h y)) ≤ R / s * Real.sqrt v := by
        rw [hsmul, abs_of_nonneg (h01 x).1]
        refine (mul_le_of_le_one_left (vecNorm_nonneg _) (h01 x).2).trans ?_
        rw [← hsv]
        exact hh x hx3 y hy3
      have h2 : vecNorm ((χ x - χ y) • h y) ≤ Cχ * Real.sqrt (9 * d) * Real.sqrt v / s * R := by
        rw [hsmul]
        exact mul_le_mul hχv (hb y hy3) (vecNorm_nonneg _) (by positivity)
      refine (add_le_add h1 h2).trans_eq ?_
      ring
    · rw [hsupp y hy3, zero_smul, sub_zero]
      exact hone x y hx3 hy3 hχv
  · rw [hsupp x hx3, zero_smul, zero_sub]
    have hneg : ∀ a : Vec d, vecNorm (-a) = vecNorm a := fun a ↦ by
      rw [← neg_one_smul ℝ, hsmul, abs_neg, abs_one, one_mul]
    rw [hneg]
    by_cases hy3 : y ∈ dilatedCube 3 Q
    · exact hone y x hy3 hx3 (abs_sub_comm (χ x) (χ y) ▸ hχv)
    · rw [hsupp y hy3, zero_smul]
      simpa [Homogenization.Book.Ch02.vecNorm] using htarget

/-- The Cauchy-Schwarz inequality over a family with weights. -/
theorem pairings_tsum_le_sqrt_mul_sqrt {ι : Type*} {w a b : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑' i, ENNReal.ofReal (w i * a i * b i) ≤
      (∑' i, ENNReal.ofReal (w i * a i ^ 2)) ^ (1 / 2 : ℝ) *
        (∑' i, ENNReal.ofReal (w i * b i ^ 2)) ^ (1 / 2 : ℝ) := by
  have hsq : ∀ (c : ι → ℝ), (∀ i, 0 ≤ c i) → ∀ i,
      ENNReal.ofReal (Real.sqrt (w i) * c i) ^ (2 : ℝ) = ENNReal.ofReal (w i * c i ^ 2) := by
    intro c hc i
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hc i)) zero_le_two,
      Real.rpow_two, mul_pow, Real.sq_sqrt (hw i)]
  have hprod : ∀ i, ENNReal.ofReal (w i * a i * b i) =
      ENNReal.ofReal (Real.sqrt (w i) * a i) * ENNReal.ofReal (Real.sqrt (w i) * b i) := by
    intro i
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (ha i))]
    congr 1
    linear_combination (-(a i * b i)) * Real.mul_self_sqrt (hw i)
  refine ENNReal.summable.tsum_le_of_sum_le fun s ↦ ?_
  simp only [hprod]
  refine (ENNReal.inner_le_Lp_mul_Lq s _ _ Real.HolderConjugate.two_two).trans ?_
  simp only [hsq a ha, hsq b hb]
  exact mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.sum_le_tsum _) (by norm_num))
    (ENNReal.rpow_le_rpow (ENNReal.sum_le_tsum _) (by norm_num))

/-- `ε_far² = σ̄_{L'} |W'| ∑_Q |Q| Γ_Q(ψ)²` for `∇ψ ∈ L²(W)`. -/
theorem pairings_farEnergySq_eq [NeZero d] {σbar : ℤ → ℝ} (hσ : ∀ k, 0 ≤ σbar k)
    (W' : Set (Vec d)) (L' : ℤ) {Dψ : Vec d → Vec d}
    (hD : MemLp Dψ 2 (volume.restrict (patch W' L'))) :
    farEnergySq σbar W' L' Dψ = ENNReal.ofReal (σbar L' * (volume W').toReal) *
      ∑' Q : whitneyCubes W' L', ENNReal.ofReal (cubeVolume Q.1 *
        (Real.sqrt (σbar (Q.1.scale + 2)) *
          vectorNormalizedL2On (dilatedCube 5 Q.1) Dψ) ^ 2) := by
  unfold farEnergySq
  congr 1
  refine tsum_congr fun Q ↦ ?_
  rw [ENNReal.ofReal_mul (cubeVolume_pos Q.1).le]
  congr 1
  have hsub : dilatedCube 5 Q.1 ⊆ patch W' L' :=
    (dilatedCube_mono Q.1 (by norm_num)).trans (whitney_partition_b Q.2).2.2.2.2
  have hI : IntegrableOn (fun x ↦ σbar (Q.1.scale + 2) * vecNormSq (Dψ x))
      (dilatedCube 5 Q.1) :=
    (pairings_integrableOn_vecNormSq
      (hD.mono_measure (Measure.restrict_mono hsub le_rfl))).const_mul _
  have hvol : 0 < (volume (dilatedCube 5 Q.1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _
      (mul_pos (by norm_num) (mul_pos (by norm_num) (zpow_pos three_pos _)))).ne'
      measure_ball_lt_top.ne
  rw [setLAverage_eq, ← ofReal_integral_eq_lintegral_ofReal hI
    (ae_of_all _ fun x ↦ mul_nonneg (hσ _) (vecNormSq_nonneg _)), mul_pow,
    Real.sq_sqrt (hσ _), pairings_vectorNormalizedL2On_sq]
  have heq : σbar (Q.1.scale + 2) * ((volume (dilatedCube 5 Q.1)).toReal⁻¹ *
        ∫ x in dilatedCube 5 Q.1, vecNormSq (Dψ x)) =
      (∫ x in dilatedCube 5 Q.1, σbar (Q.1.scale + 2) * vecNormSq (Dψ x)) /
        (volume (dilatedCube 5 Q.1)).toReal := by
    rw [integral_const_mul]
    ring
  have htop : volume (dilatedCube 5 Q.1) ≠ ∞ := measure_ball_lt_top.ne
  rw [heq, ENNReal.ofReal_div_of_pos hvol, ENNReal.ofReal_toReal htop]

/-- `∑_Q |Q| (x_Q M(81Q;F) + p_Q δ_Q)² ≤ 2 |W'| (𝔐[x;F] + 𝔐^δ)` when all `δ_Q` are finite. -/
theorem pairings_tsum_sq_le {σbar : ℤ → ℝ} {W' : Set (Vec d)} {L' : ℤ}
    (hW : 0 < (volume W').toReal) (x p : TriadicCube d → ℝ) (F : Vec d → ℝ)
    (g : Vec d → Vec d)
    (hfin : ∀ Q : whitneyCubes W' L',
      sizeDelta σbar (Q.1.scale + 4) (cube (cubeCenter Q.1) (Q.1.scale + 4)) g ≠ ∞) :
    ∑' Q : whitneyCubes W' L', ENNReal.ofReal (cubeVolume Q.1 *
        (x Q.1 * cubeOscillation (cube (cubeCenter Q.1) (Q.1.scale + 4)) (Q.1.scale + 4) F +
          p Q.1 * (sizeDelta σbar (Q.1.scale + 4)
            (cube (cubeCenter Q.1) (Q.1.scale + 4)) g).toReal) ^ 2) ≤
      ENNReal.ofReal (2 * (volume W').toReal) *
        (whitneySum W' L' x F + whitneyForcingSum σbar W' L' p g) := by
  unfold whitneySum whitneyForcingSum
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun Q ↦ ?_
  set M := cubeOscillation (cube (cubeCenter Q.1) (Q.1.scale + 4)) (Q.1.scale + 4) F with hM
  set D := sizeDelta σbar (Q.1.scale + 4) (cube (cubeCenter Q.1) (Q.1.scale + 4)) g with hD
  have hv := (cubeVolume_pos Q.1).le
  have hr : 0 ≤ cubeVolume Q.1 / (volume W').toReal := div_nonneg hv hW.le
  have h1 : 0 ≤ cubeVolume Q.1 / (volume W').toReal * x Q.1 ^ 2 * M ^ 2 :=
    mul_nonneg (mul_nonneg hr (sq_nonneg _)) (sq_nonneg _)
  have h2 : 0 ≤ cubeVolume Q.1 / (volume W').toReal * p Q.1 ^ 2 := mul_nonneg hr (sq_nonneg _)
  have hD2 : D ^ 2 = ENNReal.ofReal (D.toReal ^ 2) := by
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin Q)]
  rw [hD2, ← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_add h1 (mul_nonneg h2 (sq_nonneg _)),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (x Q.1 * M + p Q.1 * D.toReal) ^ 2 ≤
      2 * ((x Q.1 * M) ^ 2 + (p Q.1 * D.toReal) ^ 2) := by
    nlinarith only [sq_nonneg (x Q.1 * M - p Q.1 * D.toReal)]
  refine (mul_le_mul_of_nonneg_left h3 hv).trans_eq ?_
  field_simp

end AnomalousScaling.LocalStability
