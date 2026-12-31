module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import Mathlib.Probability.Distributions.Gaussian.Real
public import ScalarMultifractal.Typical.Fluctuations.ScalarTest
public import ScalarMultifractal.Typical.Height.SampledLaw
import IntermittentField.Variance.Main.Cells
import ScalarMultifractal.Typical.Fluctuations.Approx
import ScalarMultifractal.Typical.Height.Trace

/-! # From smooth tests to the law of a sampled cell (Proposition 10.11, Steps 2 and 3)

Source: `sections/10b-heights.tex:139-143`. The convergence of the averages `⨍_Q Y_Q f(z(Y_Q))` for
smooth compactly supported `f`, the convergence of the total mass and a bound of the exponential
moments give the convergence in probability of the means under the normalized weights, for all
continuous tests of at most quadratic growth. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Typical.Fluctuations

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- One law: the error of a test of quadratic growth. -/
private theorem lintegral_growth_le {P : Measure Ω} [IsProbabilityMeasure P] {I : Set (Fin d → ℤ)}
    (hI : I.Finite) {Y : I → Ω → ℝ}
    (mY : ∀ y, Measurable (Y y)) (h0 : ∀ᵐ ω ∂P, ∀ y, 0 ≤ Y y ω) {m σ k B ε : ℝ} (hk : 0 < k)
    (hε : 0 ≤ ε) (hB0 : 0 ≤ B) {F f : ℝ → ℝ}
    (hf : Measurable f) (hFf : ∀ z, |F z - f z| ≤ ε * (Real.exp z + Real.exp (-z)))
    (iF : Integrable F (gaussianReal 0 1))
    (if' : Integrable f (gaussianReal 0 1))
    (hB : ∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ logTest (fun z ↦ Real.exp z + Real.exp (-z)) m σ
      (Y y ω)) ∂P ≤ ENNReal.ofReal B) :
    ∫⁻ ω, ENNReal.ofReal |(cellAvg I fun y ↦ logTest F m σ (Y y ω)) - k *
      ∫ z, F z ∂gaussianReal 0 1| ∂P ≤
      ∫⁻ ω, ENNReal.ofReal |(cellAvg I fun y ↦ logTest f m σ (Y y ω)) - k *
        ∫ z, f z ∂gaussianReal 0 1| ∂P +
        ENNReal.ofReal (ε * (B + k * ∫ z, (Real.exp z + Real.exp (-z)) ∂gaussianReal 0 1)) := by
  have := hI.fintype
  set G := ∫ z, (Real.exp z + Real.exp (-z)) ∂gaussianReal 0 1 with hG
  have hG0 : 0 ≤ G := integral_nonneg fun z ↦ by positivity
  have hm : |∫ z, F z ∂gaussianReal 0 1 - ∫ z, f z ∂gaussianReal 0 1| ≤ ε * G := by
    rw [← integral_sub iF if', hG, ← integral_const_mul]
    exact abs_integral_le_integral_abs.trans
      (integral_mono (iF.sub if').abs (integrable_exp_add_exp_neg.const_mul ε) hFf)
  have mf : Measurable fun ω ↦ cellAvg I fun y ↦ logTest f m σ (Y y ω) :=
    Height.measurable_cellAvg hI fun y ↦
      (mY y).mul (hf.comp (((Real.measurable_log.comp (mY y)).sub_const m).div_const σ))
  have mf' : Measurable fun ω ↦ ENNReal.ofReal |(cellAvg I fun y ↦ logTest f m σ (Y y ω)) - k *
    ∫ z, f z ∂gaussianReal 0 1| :=
    (continuous_abs.measurable.comp (mf.sub_const _)).ennreal_ofReal
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal |(cellAvg I fun y ↦ logTest f m σ (Y y ω)) - k *
         ∫ z, f z ∂gaussianReal 0 1| +
        (ENNReal.ofReal (ε * (k * G)) + ENNReal.ofReal ε *
          ENNReal.ofReal (cellAvg I fun y ↦ logTest (fun z ↦ Real.exp z + Real.exp (-z)) m σ
            (Y y ω)))) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [h0] with ω hω
        have hE : 0 ≤ cellAvg I fun y ↦ logTest (fun z ↦ Real.exp z + Real.exp (-z)) m σ
          (Y y ω) := by
          rw [crvar2_cellAvg_eq]
          exact mul_nonneg (by positivity)
            (Finset.sum_nonneg fun y _ ↦ mul_nonneg (hω y) (by positivity))
        rw [← ENNReal.ofReal_mul hε, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : |cellAvg I (fun y ↦ logTest F m σ (Y y ω)) - cellAvg I fun y ↦
          logTest f m σ (Y y ω)| ≤
            ε * cellAvg I fun y ↦ logTest (fun z ↦ Real.exp z + Real.exp (-z)) m σ (Y y ω) := by
          simp only [crvar2_cellAvg_eq]
          rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
            abs_of_nonneg (show (0 : ℝ) ≤ (Fintype.card I : ℝ)⁻¹ by positivity),
            mul_left_comm, Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)) (by positivity)
          simp only [logTest]
          rw [← mul_sub, abs_mul, abs_of_nonneg (hω y), mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hFf _) (hω y)
        have h2 : |k * ∫ z, F z ∂gaussianReal 0 1 - k * ∫ z, f z ∂gaussianReal 0 1| ≤
          ε * (k * G) := by
          rw [← mul_sub, abs_mul, abs_of_pos hk, mul_left_comm]
          exact mul_le_mul_of_nonneg_left hm hk.le
        rw [abs_le] at h1 h2 ⊢
        have h3 := abs_le.1 (le_refl |(cellAvg I fun y ↦ logTest f m σ (Y y ω)) - k *
          ∫ z, f z ∂gaussianReal 0 1|)
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    _ = ∫⁻ ω, ENNReal.ofReal |(cellAvg I fun y ↦ logTest f m σ (Y y ω)) - k *
      ∫ z, f z ∂gaussianReal 0 1| ∂P +
        (ENNReal.ofReal (ε * (k * G)) + ENNReal.ofReal ε *
          ∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ logTest (fun z ↦ Real.exp z + Real.exp (-z)) m σ
            (Y y ω)) ∂P) := by
        rw [lintegral_add_left mf', lintegral_add_left measurable_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const,
          measure_univ, mul_one]
    _ ≤ _ := by
        refine add_le_add le_rfl ((add_le_add le_rfl (mul_le_mul' le_rfl hB)).trans_eq ?_)
        rw [← ENNReal.ofReal_mul hε, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- One law: the mean under the normalized weights. -/
private theorem abs_weighted_sub_le {I : Set (Fin d → ℤ)} [Fintype I] {Y : I → ℝ} {F : ℝ → ℝ}
    {m σ k a : ℝ} (hk : 0 < k)
    (hY : k / 2 < cellAvg I Y) :
    |∑ᶠ y, Height.cellWeight Y y * F ((Real.log (Y y) - m) / σ) - a| ≤
      2 / k * (|(cellAvg I fun y ↦ logTest F m σ (Y y)) - k * a| + |a| * |cellAvg I Y - k|) := by
  have hA : 0 < cellAvg I Y := by linarith
  have hs : ∑ y, Y y ≠ 0 := by
    intro h
    rw [crvar2_cellAvg_eq, h, mul_zero] at hA
    exact hA.false
  have hc : (Fintype.card I : ℝ)⁻¹ ≠ 0 := by
    intro h
    rw [crvar2_cellAvg_eq, h, zero_mul] at hA
    exact hA.false
  have h1 : ∑ᶠ y, Height.cellWeight Y y * F ((Real.log (Y y) - m) / σ) =
    (cellAvg I fun y ↦ logTest F m σ (Y y)) / cellAvg I Y := by
    rw [finsum_eq_sum_of_fintype, crvar2_cellAvg_eq, crvar2_cellAvg_eq, mul_div_mul_left _ _ hc,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Height.cellWeight, finsum_eq_sum_of_fintype, ite_eq_right hs, logTest, div_mul_eq_mul_div]
  rw [h1, div_sub' hA.ne', abs_div, abs_of_pos hA, div_le_iff₀ hA]
  have h2 : |(cellAvg I fun y ↦ logTest F m σ (Y y)) - cellAvg I Y * a| ≤
      |(cellAvg I fun y ↦ logTest F m σ (Y y)) - k * a| + |a| * |cellAvg I Y - k| := by
    rw [← abs_mul]
    calc _ = |((cellAvg I fun y ↦ logTest F m σ (Y y)) - k * a) - a * (cellAvg I Y - k)| := by
           congr 1; ring
      _ ≤ _ := abs_sub _ _
  refine h2.trans ?_
  set T := |(cellAvg I fun y ↦ logTest F m σ (Y y)) - k * a| + |a| * |cellAvg I Y - k|
  have hT : 0 ≤ T := by positivity
  have h3 : 1 ≤ 2 / k * cellAvg I Y := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hk]
    linarith
  calc T ≤ T * (2 / k * cellAvg I Y) := le_mul_of_one_le_right hT h3
    _ = _ := by ring

/-- **The means under the normalized weights converge in probability**, for continuous tests of at
most quadratic growth. -/
theorem tendsto_weighted_test {P : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (P n)]
    {I : ℕ → Set (Fin d → ℤ)} (hI : ∀ n, (I n).Finite)
    {Y : ∀ n, I n → Ω → ℝ} (mY : ∀ᶠ n in atTop, ∀ y, Measurable (Y n y))
    (h0 : ∀ᶠ n in atTop, ∀ᵐ ω ∂P n, ∀ y, 0 ≤ Y n y ω)
    {m σ : ℕ → ℝ} {k : ℝ} (hk : 0 < k)
    (h1 : ∀ f : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → HasCompactSupport f →
      Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal
      |(cellAvg (I n) fun y ↦ logTest f (m n) (σ n) (Y n y ω)) - k * ∫ z, f z ∂gaussianReal 0 1| ∂P
        n) atTop (𝓝 0))
    (h2 : Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal |(cellAvg (I n) fun y ↦ Y n y ω) - k| ∂P n) atTop
      (𝓝 0)) {B : ℝ}
    (h3 : ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal (cellAvg (I n) fun y ↦
      logTest (fun z ↦ Real.exp z + Real.exp (-z)) (m n) (σ n) (Y n y ω)) ∂P n ≤ ENNReal.ofReal B)
    {F : ℝ → ℝ} (hF : Continuous F) {K : ℝ} (hK : ∀ z, |F z| ≤ K * (1 + z ^ 2)) {η : ℝ}
    (hη : 0 < η) :
    Tendsto (fun n ↦ P n {ω | η ≤ |∑ᶠ y, Height.cellWeight (fun y ↦ Y n y ω) y *
      F ((Real.log (Y n y ω) - m n) / σ n) -
      ∫ z, F z ∂gaussianReal 0 1|}) atTop (𝓝 0) := by
  set a := ∫ z, F z ∂gaussianReal 0 1
  set G := ∫ z, (Real.exp z + Real.exp (-z)) ∂gaussianReal 0 1
  have hG0 : 0 ≤ G := integral_nonneg fun z ↦ by positivity
  -- the averages
  have hA : Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal |(cellAvg (I n) fun y ↦
    logTest F (m n) (σ n) (Y n y ω)) - k * a| ∂P n) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
    rcases eq_or_ne ε ⊤ with rfl | ht
    · exact .of_forall fun n ↦ le_top
    have hδ : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' ht
    set M := max B 0 + k * G + 1
    have hM : 0 < M := by positivity
    obtain ⟨f, f1, f2, f3⟩ := exists_smooth_approx hF hK (show 0 < ε.toReal / 2 / M by positivity)
    have if' : Integrable f (gaussianReal 0 1) := by
      obtain ⟨C, hC⟩ := f1.continuous.bounded_above_of_compact_support f2
      exact Integrable.of_bound f1.continuous.aestronglyMeasurable C (.of_forall hC)
    filter_upwards [mY, h0, h3, (ENNReal.tendsto_nhds_zero.1 (h1 f f1 f2))
      (ENNReal.ofReal (ε.toReal / 2)) (by positivity)] with n n1 n2 n3 n4
    refine (lintegral_growth_le (hI n) n1 n2 hk (by positivity) (le_max_right B 0)
      f1.continuous.measurable f3 (integrable_of_growth hF hK) if'
      (n3.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))).trans
        ((add_le_add n4 (ENNReal.ofReal_le_ofReal
        (show _ ≤ ε.toReal / 2 from ?_))).trans_eq ?_)
    · rw [div_mul_eq_mul_div, div_le_iff₀ hM]
      exact mul_le_mul_of_nonneg_left (by simp only [M]; linarith) (by positivity)
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
        ENNReal.ofReal_toReal ht]
  -- Markov's inequality
  have hsum : Tendsto (fun n ↦ (∫⁻ ω, ENNReal.ofReal |(cellAvg (I n) fun y ↦ Y n y ω) - k| ∂P n) /
    ENNReal.ofReal (k / 2) +
      (∫⁻ ω, ENNReal.ofReal |(cellAvg (I n) fun y ↦ logTest F (m n) (σ n) (Y n y ω)) - k * a| ∂P n +
        ENNReal.ofReal |a| * ∫⁻ ω, ENNReal.ofReal |(cellAvg (I n) fun y ↦ Y n y ω) - k| ∂P n) /
          ENNReal.ofReal (η * k / 2)) atTop (𝓝 0) := by
    have t1 := ENNReal.Tendsto.div_const h2 (b := ENNReal.ofReal (k / 2)) (.inr (by positivity))
    have t2 :=
      ENNReal.Tendsto.div_const
      (hA.add (ENNReal.Tendsto.const_mul h2 (a := ENNReal.ofReal |a|) (.inr ENNReal.ofReal_ne_top)))
      (b := ENNReal.ofReal (η * k / 2)) (.inr (by positivity))
    simpa using t1.add t2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [mY] with n n1
  have := (hI n).fintype
  have m1 : Measurable fun ω ↦ ENNReal.ofReal |(cellAvg (I n) fun y ↦ Y n y ω) - k| :=
    (continuous_abs.measurable.comp ((Height.measurable_cellAvg (hI n) n1).sub_const
      _)).ennreal_ofReal
  have m2 : Measurable fun ω ↦ ENNReal.ofReal |(cellAvg (I n) fun y ↦
    logTest F (m n) (σ n) (Y n y ω)) - k * a| :=
    (continuous_abs.measurable.comp ((Height.measurable_cellAvg (hI n) fun y ↦
      (n1 y).mul (hF.measurable.comp
      (((Real.measurable_log.comp (n1 y)).sub_const _).div_const _))).sub_const _)).ennreal_ofReal
  have hsub : {ω | η ≤ |∑ᶠ y, Height.cellWeight (fun y ↦ Y n y ω) y *
    F ((Real.log (Y n y ω) - m n) / σ n) - a|} ⊆
      {ω | ENNReal.ofReal (k / 2) ≤ ENNReal.ofReal |(cellAvg (I n) fun y ↦ Y n y ω) - k|} ∪
      {ω | ENNReal.ofReal (η * k / 2) ≤ ENNReal.ofReal |(cellAvg (I n) fun y ↦
        logTest F (m n) (σ n) (Y n y ω)) - k * a| +
        ENNReal.ofReal |a| * ENNReal.ofReal |(cellAvg (I n) fun y ↦ Y n y ω) - k|} := by
    intro ω hω
    by_cases h : k / 2 ≤ |(cellAvg (I n) fun y ↦ Y n y ω) - k|
    · exact .inl (ENNReal.ofReal_le_ofReal h)
    · refine .inr ?_
      have h4 := (abs_lt.1 (not_le.1 h)).1
      have h5 := (show η ≤ _ from hω).trans (abs_weighted_sub_le (F := F) (m := m n) (σ :=
        σ n) (a := a) hk (by linarith))
      rw [div_mul_eq_mul_div, le_div_iff₀ hk] at h5
      change ENNReal.ofReal (η * k / 2) ≤ _
      rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · exact meas_ge_le_lintegral_div m1.aemeasurable (by positivity) ENNReal.ofReal_ne_top
  · refine (meas_ge_le_lintegral_div (m2.add (m1.const_mul _)).aemeasurable (by positivity)
      ENNReal.ofReal_ne_top).trans_eq ?_
    simp only [Pi.add_apply]
    rw [lintegral_add_left m2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end ScalarMultifractal.Typical.Fluctuations
