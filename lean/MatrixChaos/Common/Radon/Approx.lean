module

public import MatrixChaos.Common.Radon.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Approximating `𝓜(A)` by integrals of compactly supported continuous functions

A bounded open set is the increasing limit of functions in `C_c`; a bounded Borel set is the limit
in `L¹(μ)`, for any given locally finite `μ`, of functions in `C_c` with values in `[0, 1]`. In
both cases `∫ f_k d𝓜 → 𝓜(A)` follows from `L¹(ν)` convergence. (For a general Borel set there is
no monotone approximation by continuous functions.) The approximants do not depend on `𝓜`.
-/

public section

open MeasureTheory Matrix Filter Set Topology
open scoped CompactlySupported ENNReal

namespace MatrixChaos

variable {d : ℕ}


/-- A bounded open set is the increasing limit of compactly supported continuous functions with
values in `[0, 1]`; the convergence also holds in `L¹(μ)` for every locally finite `μ`. -/
theorem exists_monotone_compactlySupported_of_isOpen {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hb : Bornology.IsBounded U) :
    ∃ f : ℕ → C_c(EuclideanSpace ℝ (Fin d), ℝ), Monotone f ∧
      (∀ k x, f k x ∈ Icc (0 : ℝ) 1) ∧ (∀ k x, x ∉ U → f k x = 0) ∧
      (∀ x, Tendsto (fun k => f k x) atTop (𝓝 (U.indicator 1 x))) ∧
      ∀ μ : Measure (EuclideanSpace ℝ (Fin d)), IsLocallyFiniteMeasure μ →
        Tendsto (fun k => ∫ x, |f k x - U.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x| ∂μ)
          atTop (𝓝 0) := by
  set F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun k x => min 1 (k * Metric.infEDist x Uᶜ)
    with hF
  have htop : ∀ k x, F k x ≠ ⊤ := fun k x =>
    ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne
  have hzero : ∀ k x, x ∉ U → (F k x).toReal = 0 := fun k x hx => by
    simp [hF, Metric.infEDist_zero_of_mem (s := Uᶜ) hx]
  have hcont : ∀ k, Continuous fun x => (F k x).toReal := fun k =>
    ENNReal.continuousOn_toReal.comp_continuous
      (continuous_const.min ((ENNReal.continuous_const_mul (ENNReal.natCast_ne_top k)).comp
        Metric.continuous_infEDist)) (htop k)
  have hcs : ∀ k, HasCompactSupport fun x => (F k x).toReal := fun k =>
    HasCompactSupport.intro hb.isCompact_closure fun x hx =>
      hzero k x fun h => hx (subset_closure h)
  have hIcc : ∀ k x, (F k x).toReal ∈ Icc (0 : ℝ) 1 := fun k x =>
    ⟨ENNReal.toReal_nonneg, by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (min_le_left (1 : ℝ≥0∞) _)⟩
  have hlim : ∀ x, Tendsto (fun k => (F k x).toReal) atTop
      (𝓝 (U.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x)) := by
    intro x
    by_cases hx : x ∈ U
    · have hpos : Metric.infEDist x Uᶜ ≠ 0 := fun h0 =>
        (Metric.mem_iff_infEDist_zero_of_closed hU.isClosed_compl).2 h0 hx
      have h1 : Tendsto (fun k : ℕ => (k : ℝ≥0∞) * Metric.infEDist x Uᶜ) atTop (𝓝 ⊤) := by
        have := ENNReal.Tendsto.mul_const (b := Metric.infEDist x Uᶜ)
          ENNReal.tendsto_nat_nhds_top (Or.inl ENNReal.top_ne_zero)
        rwa [ENNReal.top_mul hpos] at this
      have h2 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp
        ((tendsto_const_nhds (x := (1 : ℝ≥0∞))).min h1)
      simpa [hx, hF, Function.comp_def] using h2
    · simp [hzero _ x hx, hx]
  refine ⟨fun k => ⟨⟨_, hcont k⟩, hcs k⟩, fun k l hkl x => ?_, hIcc, hzero, hlim, fun μ _ => ?_⟩
  · exact ENNReal.toReal_mono (htop l x)
      (min_le_min le_rfl (mul_le_mul_left (Nat.cast_le.2 hkl) _))
  · change Tendsto (fun k => ∫ x, |(F k x).toReal -
      U.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x| ∂μ) atTop (𝓝 0)
    have h := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun k x => |(F k x).toReal - U.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x|)
      (f := fun _ => 0) (U.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ))
      (fun k => ((hcont k).aestronglyMeasurable.sub
        (stronglyMeasurable_const.indicator hU.measurableSet).aestronglyMeasurable).norm)
      ((integrable_indicator_iff hU.measurableSet).2 (integrableOn_const hb.measure_lt_top.ne))
      (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · simpa using h
    · by_cases hx : x ∈ U
      · rw [Real.norm_eq_abs, abs_abs, indicator_of_mem hx, Pi.one_apply, abs_le]
        constructor <;> linarith [(hIcc k x).1, (hIcc k x).2]
      · simp [hzero k x hx, hx]
    · simpa using ((hlim x).sub_const (U.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x)).abs

/-- A bounded Borel set is the `L¹(μ)` limit of compactly supported continuous functions with
values in `[0, 1]`. Apply it to a sum of measures to approximate for several of them at once. -/
theorem exists_compactlySupported_tendsto_indicator
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsLocallyFiniteMeasure μ]
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hb : Bornology.IsBounded A) :
    ∃ f : ℕ → C_c(EuclideanSpace ℝ (Fin d), ℝ), (∀ k x, f k x ∈ Icc (0 : ℝ) 1) ∧
      Tendsto (fun k => ∫ x, |f k x - A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x| ∂μ)
        atTop (𝓝 0) := by
  have hA1 : Integrable (A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) μ :=
    (integrable_indicator_iff hA).2 (integrableOn_const hb.measure_lt_top.ne)
  have key : ∀ k : ℕ, ∃ f : C_c(EuclideanSpace ℝ (Fin d), ℝ), (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      ∫ x, |f x - A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x| ∂μ ≤ 1 / (k + 1) := by
    intro k
    obtain ⟨g, hgs, hg, hgc, hgi⟩ :=
      hA1.exists_hasCompactSupport_integral_sub_le (ε := 1 / (k + 1)) (by positivity)
    refine ⟨⟨⟨fun x => max 0 (min 1 (g x)), continuous_const.max (continuous_const.min hgc)⟩,
      hgs.comp_left (g := fun t : ℝ => max 0 (min 1 t)) (by simp)⟩,
      fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
    refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
      (hA1.sub hgi).norm (Eventually.of_forall fun x => ?_)) hg
    change |max 0 (min 1 (g x)) - A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x| ≤
      |A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x - g x|
    have h01 : A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x ∈ Icc (0 : ℝ) 1 := by
      by_cases hx : x ∈ A <;> simp [hx]
    have hproj : max 0 (min 1 (A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x)) =
        A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      rw [min_eq_right h01.2, max_eq_right h01.1]
    rw [abs_sub_comm (A.indicator _ x)]
    conv_lhs => rw [← hproj]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)
  choose f hf01 hf using key
  exact ⟨f, hf01, squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) hf
    tendsto_one_div_add_atTop_nhds_zero_nat⟩

end MatrixChaos
