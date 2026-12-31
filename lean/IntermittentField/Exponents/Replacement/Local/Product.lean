module

public import AnomalousScaling.Prelim.HomogDet.Besov
import Mathlib.Probability.Moments.Variance

/-!
# Local estimates for Lemma 8.3: the product estimate

Step 4 of the proof of Lemma 8.3 (sections/08-exponents.tex:119–128), on one cube `Q` with its
projections `P_j = cubeProjection Q j`: for a bounded Lipschitz function `b`,
`‖(1 - P_j)(bψ)‖ ≤ ‖b‖_∞ ‖(1 - P_j)ψ‖ + L 3^{ℓ-j} ‖ψ‖` (`exrepl_product_projection`), where
`‖(1 - P_j)ψ‖ = √(cubeBesovDepthAverage Q 2 ψ j)`.
-/

public section

open MeasureTheory Homogenization ProbabilityTheory
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

theorem exrepl_loc_sq_eq (R : TriadicCube d) {f : Vec d → ℝ}
    (hf : MemLp f 2 (normalizedCubeMeasure R)) :
    cubeLpNorm R 2 f ^ 2 = ∫ x, f x ^ 2 ∂normalizedCubeMeasure R := by
  have h := cubeLpNorm_rpow_eq_cubeAverage_norm_rpow R 2 f (by norm_num) (by norm_num) hf
  rw [cubeAverage_eq_integral_normalizedCubeMeasure] at h
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h

theorem exrepl_loc_osc_le (R : TriadicCube d) {f : Vec d → ℝ}
    (hf : MemLp f 2 (normalizedCubeMeasure R)) (c : ℝ) :
    cubeBesovOscillation R 2 f ≤ cubeLpNorm R 2 (fun x ↦ f x - c) := by
  have : IsProbabilityMeasure (normalizedCubeMeasure R) := ⟨normalizedCubeMeasure_apply_univ R⟩
  have hfc : MemLp (fun x ↦ f x - c) 2 (normalizedCubeMeasure R) := hf.sub (memLp_const c)
  have hfl : MemLp (cubeFluctuation R f) 2 (normalizedCubeMeasure R) := hf.sub (memLp_const _)
  refine le_of_sq_le_sq ?_ (cubeLpNorm_nonneg _ _ _)
  rw [cubeBesovOscillation, exrepl_loc_sq_eq R hfl, exrepl_loc_sq_eq R hfc]
  have h1 : variance f (normalizedCubeMeasure R) =
      ∫ x, cubeFluctuation R f x ^ 2 ∂normalizedCubeMeasure R := by
    rw [variance_eq_integral hf.aemeasurable]
    simp only [cubeFluctuation, cubeAverage_eq_integral_normalizedCubeMeasure]
  have h2 := variance_le_expectation_sq (μ := normalizedCubeMeasure R)
    (X := fun x ↦ f x - c) hfc.aestronglyMeasurable
  rw [variance_sub_const hf.aestronglyMeasurable] at h2
  exact h1 ▸ h2

theorem exrepl_loc_abs_avg_le (R : TriadicCube d) {f : Vec d → ℝ}
    (hf : MemLp f 2 (normalizedCubeMeasure R)) :
    |cubeAverage R f| ≤ cubeLpNorm R 2 f := by
  have : IsProbabilityMeasure (normalizedCubeMeasure R) := ⟨normalizedCubeMeasure_apply_univ R⟩
  refine abs_le_of_sq_le_sq ?_ (cubeLpNorm_nonneg _ _ _)
  rw [exrepl_loc_sq_eq R hf, cubeAverage_eq_integral_normalizedCubeMeasure]
  have := variance_nonneg f (normalizedCubeMeasure R)
  rw [variance_eq_sub hf] at this
  simp only [Pi.pow_apply] at this
  linarith

theorem exrepl_loc_mem_cubeSet (R : TriadicCube d) :
    (fun i ↦ (R.index i : ℝ) * cubeScaleFactor R) ∈ cubeSet R := by
  intro i
  have : 0 < cubeScaleFactor R := zpow_pos (by norm_num) _
  constructor <;> nlinarith

theorem exrepl_loc_lp_affine_le (R : TriadicCube d) {f : Vec d → ℝ}
    (hf : MemLp f 2 (normalizedCubeMeasure R)) {M k : ℝ} (hM : 0 ≤ M) (hk : 0 ≤ k) :
    cubeLpNorm R 2 (fun x ↦ M * ‖f x‖ + k) ≤ M * cubeLpNorm R 2 f + k := by
  have hA : MemLp (fun x ↦ M * ‖f x‖) 2 (normalizedCubeMeasure R) := hf.norm.const_mul M
  have hK : MemLp (fun _ : Vec d ↦ k) 2 (normalizedCubeMeasure R) := memLp_const k
  have h : eLpNorm (fun x ↦ M * ‖f x‖ + k) 2 (normalizedCubeMeasure R) ≤
      eLpNorm (fun x ↦ M * ‖f x‖) 2 (normalizedCubeMeasure R) +
        eLpNorm (fun _ : Vec d ↦ k) 2 (normalizedCubeMeasure R) :=
    eLpNorm_add_le (f := fun x ↦ M * ‖f x‖) (g := fun _ : Vec d ↦ k) (by norm_num)
  have hA' : eLpNorm (fun x ↦ M * ‖f x‖) 2 (normalizedCubeMeasure R) =
      ENNReal.ofReal M * eLpNorm f 2 (normalizedCubeMeasure R) := by
    have := eLpNorm_const_smul (μ := normalizedCubeMeasure R) (p := 2) M (fun x ↦ ‖f x‖)
    rw [Real.enorm_eq_ofReal hM, eLpNorm_norm _ hf.aestronglyMeasurable] at this
    exact this
  have hK' : eLpNorm (fun _ : Vec d ↦ k) 2 (normalizedCubeMeasure R) = ENNReal.ofReal k := by
    rw [eLpNorm_const k (by norm_num) (normalizedCubeMeasure_ne_zero R),
      normalizedCubeMeasure_apply_univ]
    simp [Real.enorm_eq_ofReal hk]
  have hne : eLpNorm f 2 (normalizedCubeMeasure R) ≠ ∞ := hf.eLpNorm_ne_top
  have hfin : ENNReal.ofReal M * eLpNorm f 2 (normalizedCubeMeasure R) + ENNReal.ofReal k ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne, ENNReal.ofReal_ne_top⟩
  have := ENNReal.toReal_mono hfin (hA' ▸ hK' ▸ h)
  unfold cubeLpNorm
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, ENNReal.toReal_ofReal hk] at this
  exact this

theorem exrepl_loc_osc_mul_le (R : TriadicCube d) {ψ b : Vec d → ℝ}
    (hψ : MemLp ψ 2 (normalizedCubeMeasure R)) (hbm : Measurable b) {M t : ℝ}
    (hM : ∀ x ∈ cubeSet R, |b x| ≤ M) (ht : ∀ x ∈ cubeSet R, ∀ y ∈ cubeSet R, |b x - b y| ≤ t) :
    cubeBesovOscillation R 2 (fun x ↦ b x * ψ x) ≤
      M * cubeBesovOscillation R 2 ψ + t * cubeLpNorm R 2 ψ := by
  have : IsProbabilityMeasure (normalizedCubeMeasure R) := ⟨normalizedCubeMeasure_apply_univ R⟩
  set μ := normalizedCubeMeasure R with hμ
  set x₀ := fun i ↦ (R.index i : ℝ) * cubeScaleFactor R
  have hx₀ : x₀ ∈ cubeSet R := exrepl_loc_mem_cubeSet R
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀ hx₀)
  have ht0 : 0 ≤ t := (abs_nonneg _).trans (ht x₀ hx₀ x₀ hx₀)
  have hae : ∀ᵐ x ∂μ, x ∈ cubeSet R := by
    rw [hμ, normalizedCubeMeasure, cubeMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem (measurableSet_cubeSet R)) _
  have hbψ : MemLp (fun x ↦ b x * ψ x) 2 μ := by
    refine hψ.of_le_mul (c := M) (hbm.aestronglyMeasurable.mul hψ.aestronglyMeasurable) ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM x hx) (abs_nonneg _)
  set m := cubeAverage R ψ with hm
  have hψ' : MemLp (fun x ↦ ψ x - m) 2 μ := hψ.sub (memLp_const _)
  have hg : MemLp (fun x ↦ M * ‖ψ x - m‖ + t * |m|) 2 μ :=
    (hψ'.norm.const_mul M).add (memLp_const _)
  have hle : cubeLpNorm R 2 (fun x ↦ b x * ψ x - b x₀ * m) ≤
      cubeLpNorm R 2 (fun x ↦ M * ‖ψ x - m‖ + t * |m|) := by
    unfold cubeLpNorm
    refine ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae_real (hbψ.sub (memLp_const _)).aestronglyMeasurable ?_)
    filter_upwards [hae] with x hx
    have h1 : b x * ψ x - b x₀ * m = b x * (ψ x - m) + m * (b x - b x₀) := by ring
    rw [h1, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM x hx) (abs_nonneg _)
    · rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (ht x hx x₀ hx₀) (abs_nonneg _)
  refine (exrepl_loc_osc_le R hbψ (b x₀ * m)).trans (hle.trans ?_)
  refine (exrepl_loc_lp_affine_le R hψ' hM0 (mul_nonneg ht0 (abs_nonneg _))).trans ?_
  have := exrepl_loc_abs_avg_le R hψ
  change M * cubeBesovOscillation R 2 ψ + t * |m| ≤ _
  nlinarith

theorem exrepl_loc_depthAvg_eq (Q : TriadicCube d) (u : Vec d → ℝ) (j : ℕ) :
    cubeBesovDepthAverage Q 2 u j =
      descendantsAverage Q j (fun R ↦ cubeBesovOscillation R 2 u ^ 2) := by
  unfold cubeBesovDepthAverage
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

theorem exrepl_loc_avg_lp_sq (Q : TriadicCube d) {ψ : Vec d → ℝ}
    (hψ : MemLp ψ 2 (normalizedCubeMeasure Q)) (j : ℕ) :
    descendantsAverage Q j (fun R ↦ cubeLpNorm R 2 ψ ^ 2) = cubeLpNorm Q 2 ψ ^ 2 := by
  have hint : IntegrableOn (fun x ↦ ψ x ^ 2) (cubeSet Q) volume :=
    integrableOn_of_integrable_normalizedCubeMeasure Q (hψ.integrable_sq)
  have h1 : ∀ R ∈ descendantsAtDepth Q j, cubeLpNorm R 2 ψ ^ 2 = cubeAverage R (fun x ↦ ψ x ^ 2) := by
    intro R hR
    rw [exrepl_loc_sq_eq R (memLp_on_descendant_of_memLp hR hψ), cubeAverage_eq_integral_normalizedCubeMeasure]
  rw [exrepl_loc_sq_eq Q hψ, ← cubeAverage_eq_integral_normalizedCubeMeasure,
    cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn Q j _ hint]
  unfold descendantsAverage
  exact congrArg _ (Finset.sum_congr rfl h1)


theorem exrepl_loc_norm_sub_le (R : TriadicCube d) {x y : Vec d} (hx : x ∈ cubeSet R)
    (hy : y ∈ cubeSet R) : ‖x - y‖ ≤ cubeScaleFactor R := by
  have hs : 0 ≤ cubeScaleFactor R := (zpow_pos (by norm_num) _).le
  refine (pi_norm_le_iff_of_nonneg hs).2 fun i ↦ ?_
  rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]
  have h1 := hx i
  have h2 := hy i
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

theorem exrepl_product_projection (Q : TriadicCube d) {ψ b : Vec d → ℝ}
    (hψ : MemLp ψ 2 (normalizedCubeMeasure Q)) {M L : ℝ} (hL0 : 0 ≤ L)
    (hM : ∀ x, |b x| ≤ M) (hL : ∀ x y, |b x - b y| ≤ L * ‖x - y‖) (j : ℕ) :
    √(cubeBesovDepthAverage Q 2 (fun x ↦ b x * ψ x) j) ≤
      M * √(cubeBesovDepthAverage Q 2 ψ j) +
        L * (cubeScaleFactor Q / (3 : ℝ) ^ j) * cubeLpNorm Q 2 ψ := by
  have hbm : Measurable b := by
    refine (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun x y ↦ ?_).continuous.measurable
    simpa [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal L hL0] using hL x y
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set t : ℝ := L * (cubeScaleFactor Q / (3 : ℝ) ^ j) with ht
  have ht0 : 0 ≤ t := mul_nonneg hL0 (div_nonneg (zpow_pos (by norm_num) _).le (by positivity))
  let A : TriadicCube d → Bool → ℝ := fun R i ↦
    if i then M * cubeBesovOscillation R 2 ψ else t * cubeLpNorm R 2 ψ
  have hlocal : ∀ R ∈ descendantsAtDepth Q j, cubeBesovOscillation R 2 (fun x ↦ b x * ψ x) ≤
      ∑ i ∈ (Finset.univ : Finset Bool), A R i := by
    intro R hR
    have h := exrepl_loc_osc_mul_le R (memLp_on_descendant_of_memLp hR hψ) hbm (M := M) (t := t)
      (fun x _ ↦ hM x) fun x hx y hy ↦ (hL x y).trans ?_
    · simpa [A, add_comm] using h
    · rw [ht, ← cubeScaleFactor_descendant_eq_div_pow hR]
      exact mul_le_mul_of_nonneg_left (exrepl_loc_norm_sub_le R hx hy) hL0
  have hA0 : ∀ R ∈ descendantsAtDepth Q j, ∀ i ∈ (Finset.univ : Finset Bool), 0 ≤ A R i := by
    intro R _ i _
    cases i <;> simp only [A, Bool.false_eq_true, ↓reduceIte] <;>
      exact mul_nonneg (by assumption) (by first | exact cubeBesovOscillation_nonneg _ _ _ | exact cubeLpNorm_nonneg _ _ _)
  have hmink := descendantsAverage_L2_sum_le_sum_descendantsAverage_L2 Q j Finset.univ A hA0
  have hmono : descendantsAverage Q j (fun R ↦ cubeBesovOscillation R 2 (fun x ↦ b x * ψ x) ^ 2) ≤
      descendantsAverage Q j (fun R ↦ (∑ i ∈ (Finset.univ : Finset Bool), A R i) ^ 2) :=
    descendantsAverage_le_descendantsAverage Q j fun R hR ↦
      pow_le_pow_left₀ (cubeBesovOscillation_nonneg _ _ _) (hlocal R hR) 2
  rw [exrepl_loc_depthAvg_eq, exrepl_loc_depthAvg_eq, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  refine (Real.rpow_le_rpow (descendantsAverage_nonneg _ _ _ fun R _ ↦ sq_nonneg _) hmono
    (by norm_num)).trans (hmink.trans ?_)
  simp only [Fintype.sum_bool, A, ite_true, Bool.false_eq_true, ite_false]
  have hc : ∀ (c : ℝ), 0 ≤ c → ∀ F : TriadicCube d → ℝ,
      (descendantsAverage Q j fun R ↦ (c * F R) ^ 2) ^ (1 / 2 : ℝ) =
        c * (descendantsAverage Q j fun R ↦ F R ^ 2) ^ (1 / 2 : ℝ) := by
    intro c hc F
    simp_rw [mul_pow]
    rw [descendantsAverage_mul_left, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  rw [hc M hM0, hc t ht0, exrepl_loc_avg_lp_sq Q hψ, ← Real.sqrt_eq_rpow (cubeLpNorm Q 2 ψ ^ 2),
    Real.sqrt_sq (cubeLpNorm_nonneg _ _ _)]

end IntermittentField
