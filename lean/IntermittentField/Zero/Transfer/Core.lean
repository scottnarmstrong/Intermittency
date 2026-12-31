module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Transfer of limits: the `L¹` core

If `Z N` is tight and `Z N - Z₀ N → 0` in probability, then `g (Z N) - g (Z₀ N) → 0` in `L¹` for
every continuous `g` with `L²`-bounded `g (Z N)` and `g (Z₀ N)` (09:5–6: "tends to zero in
probability, `X` being tight and `g` uniformly continuous on compact sets ... uniformly
integrable, being bounded in `L²`").
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace IntermittentField

/-- A family of nonnegative extended reals that is eventually at most `η · K` for every `η > 0`
tends to `0` when `K ≠ ∞`. -/
theorem zlim_tendsto_zero_of_le_mul {f : ℕ → ℝ≥0∞} {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop, f N ≤ ENNReal.ofReal η * K) :
    Tendsto f atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  rcases eq_or_ne ε ⊤ with rfl | hε'
  · exact Eventually.of_forall fun _ ↦ le_top
  have hpos : 0 < ε.toReal / (K.toReal + 1) :=
    div_pos (ENNReal.toReal_pos hε.ne' hε') (by positivity)
  filter_upwards [h _ hpos] with N hN
  refine hN.trans ?_
  have : ENNReal.ofReal (ε.toReal / (K.toReal + 1)) * K
      = ENNReal.ofReal (ε.toReal / (K.toReal + 1) * K.toReal) := by
    rw [ENNReal.ofReal_mul hpos.le, ENNReal.ofReal_toReal hK]
  rw [this]
  calc _ ≤ ENNReal.ofReal ε.toReal := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [ENNReal.toReal_nonneg (a := ε), ENNReal.toReal_nonneg (a := K)]
    _ = ε := ENNReal.ofReal_toReal hε'

/-- **`L¹` core of the transfer.** Let `Z N - Z₀ N → 0` in probability, `Z N` tight, `g`
continuous and `∫ (‖g (Z N)‖ + ‖g (Z₀ N)‖)² ≤ C < ∞` eventually. Then
`∫ ‖g (Z N) - g (Z₀ N)‖ → 0`. -/
theorem zlim_lintegral_sub_tendsto_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (μ : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (μ N)] (Z Z₀ : ∀ N, Ω N → E)
    (hZ : ∀ᶠ N in atTop, AEMeasurable (Z N) (μ N))
    (hZ₀ : ∀ᶠ N in atTop, AEMeasurable (Z₀ N) (μ N))
    (hprob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ μ N {ω | ε ≤ ‖Z N ω - Z₀ N ω‖}) atTop (𝓝 0))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᶠ N in atTop,
      μ N {ω | R < ‖Z N ω‖} ≤ ENNReal.ofReal ε)
    {g : E → ℝ} (hg : Continuous g) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hL2 : ∀ᶠ N in atTop,
      ∫⁻ ω, (‖g (Z N ω)‖ₑ + ‖g (Z₀ N ω)‖ₑ) ^ 2 ∂μ N ≤ C) :
    Tendsto (fun N ↦ ∫⁻ ω, ‖g (Z N ω) - g (Z₀ N ω)‖ₑ ∂μ N) atTop (𝓝 0) := by
  refine zlim_tendsto_zero_of_le_mul (K := 1 + 2 * C ^ (1 / 2 : ℝ)) ?_ fun η hη ↦ ?_
  · exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      ENNReal.mul_ne_top (by simp) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC)⟩
  obtain ⟨R, hR⟩ := htight (η ^ 2) (by positivity)
  -- uniform continuity of `g` on the ball of radius `R + 1`
  obtain ⟨δ, hδ, hδg⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x y : E, ‖x‖ ≤ max R 0 → ‖x - y‖ < δ →
      |g x - g y| < η := by
    have hc : IsCompact (Metric.closedBall (0 : E) (max R 0 + 1)) := isCompact_closedBall _ _
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
      (hc.uniformContinuousOn_of_continuous hg.continuousOn) η hη
    refine ⟨min δ 1, lt_min hδ one_pos, fun x y hx hxy ↦ ?_⟩
    have hy : ‖y‖ ≤ max R 0 + 1 := by
      have h1 := norm_sub_norm_le y x
      rw [norm_sub_rev y x] at h1
      linarith [lt_of_lt_of_le hxy (min_le_right δ 1)]
    exact h x (by simpa using hx.trans (by linarith)) y (by simpa using hy)
      (by rw [dist_eq_norm]; exact lt_of_lt_of_le hxy (min_le_left _ _))
  have hP := ENNReal.tendsto_nhds_zero.1 (hprob δ hδ) (ENNReal.ofReal (η ^ 2))
    (ENNReal.ofReal_pos.2 (by positivity))
  filter_upwards [hZ, hZ₀, hP, hR, hL2] with N hZN hZ₀N hPN hRN hCN
  set B : Set (Ω N) := {ω | R < ‖Z N ω‖} ∪ {ω | δ ≤ ‖Z N ω - Z₀ N ω‖} with hB
  have hμB : μ N B ≤ 2 * ENNReal.ofReal η ^ 2 := by
    refine (measure_union_le _ _).trans ?_
    rw [two_mul, ← ENNReal.ofReal_pow hη.le]
    exact add_le_add hRN hPN
  obtain ⟨B', hBB', hB'm, hB'eq⟩ := exists_measurable_superset (μ N) B
  have hgZ : AEMeasurable (fun ω ↦ g (Z N ω)) (μ N) := hg.measurable.comp_aemeasurable hZN
  have hgZ₀ : AEMeasurable (fun ω ↦ g (Z₀ N ω)) (μ N) := hg.measurable.comp_aemeasurable hZ₀N
  have hab : AEMeasurable (fun ω ↦ ‖g (Z N ω)‖ₑ + ‖g (Z₀ N ω)‖ₑ) (μ N) :=
    hgZ.enorm.add hgZ₀.enorm
  have hpt : ∀ ω, ‖g (Z N ω) - g (Z₀ N ω)‖ₑ ≤
      ENNReal.ofReal η + B'.indicator 1 ω * (‖g (Z N ω)‖ₑ + ‖g (Z₀ N ω)‖ₑ) := by
    intro ω
    by_cases hω : ω ∈ B
    · have : B'.indicator (1 : Ω N → ℝ≥0∞) ω = 1 := by simp [hBB' hω]
      rw [this, one_mul]
      exact enorm_sub_le.trans le_add_self
    · simp only [hB, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hω
      have := hδg (Z N ω) (Z₀ N ω) (hω.1.trans (le_max_left _ _)) hω.2
      rw [Real.enorm_eq_ofReal_abs]
      exact (ENNReal.ofReal_le_ofReal this.le).trans le_self_add
  have hH : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  calc ∫⁻ ω, ‖g (Z N ω) - g (Z₀ N ω)‖ₑ ∂μ N
      ≤ ∫⁻ ω, (ENNReal.ofReal η + B'.indicator 1 ω * (‖g (Z N ω)‖ₑ + ‖g (Z₀ N ω)‖ₑ)) ∂μ N :=
        lintegral_mono hpt
    _ = ENNReal.ofReal η + ∫⁻ ω, (B'.indicator (1 : Ω N → ℝ≥0∞) *
          fun ω ↦ ‖g (Z N ω)‖ₑ + ‖g (Z₀ N ω)‖ₑ) ω ∂μ N := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        rfl
    _ ≤ ENNReal.ofReal η + (∫⁻ ω, (B'.indicator (1 : Ω N → ℝ≥0∞) ω) ^ (2 : ℝ) ∂μ N) ^ (1 / 2 : ℝ) *
          (∫⁻ ω, (‖g (Z N ω)‖ₑ + ‖g (Z₀ N ω)‖ₑ) ^ (2 : ℝ) ∂μ N) ^ (1 / 2 : ℝ) := by
        gcongr
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq (μ N) hH (measurable_one.indicator hB'm).aemeasurable hab
    _ ≤ ENNReal.ofReal η + (2 * ENNReal.ofReal η) * C ^ (1 / 2 : ℝ) := by
        gcongr
        · have h1 : ∫⁻ ω, (B'.indicator (1 : Ω N → ℝ≥0∞) ω) ^ (2 : ℝ) ∂μ N ≤
              (2 * ENNReal.ofReal η) ^ 2 := by
            have : ∀ ω, (B'.indicator (1 : Ω N → ℝ≥0∞) ω) ^ (2 : ℝ) = B'.indicator 1 ω := fun ω ↦ by
              by_cases h : ω ∈ B' <;> simp [h]
            simp_rw [this]
            rw [lintegral_indicator_one hB'm, hB'eq]
            refine hμB.trans ?_
            calc 2 * ENNReal.ofReal η ^ 2 ≤ 4 * ENNReal.ofReal η ^ 2 := by gcongr; norm_num
              _ = _ := by ring
          calc _ ≤ ((2 * ENNReal.ofReal η) ^ 2) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
            _ = _ := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
        · simp_rw [ENNReal.rpow_two]
          exact hCN
    _ = _ := by ring

/-- The `L¹` core for a bounded continuous `g`: closeness in probability and tightness suffice. -/
theorem zlim_lintegral_sub_tendsto_zero_bcf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (μ : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (μ N)] (Z Z₀ : ∀ N, Ω N → E)
    (hZ : ∀ᶠ N in atTop, AEMeasurable (Z N) (μ N))
    (hZ₀ : ∀ᶠ N in atTop, AEMeasurable (Z₀ N) (μ N))
    (hprob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ μ N {ω | ε ≤ ‖Z N ω - Z₀ N ω‖}) atTop (𝓝 0))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᶠ N in atTop,
      μ N {ω | R < ‖Z N ω‖} ≤ ENNReal.ofReal ε) (g : E →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫⁻ ω, ‖g (Z N ω) - g (Z₀ N ω)‖ₑ ∂μ N) atTop (𝓝 0) := by
  have hbd : ∀ x, ‖g x‖ₑ ≤ ENNReal.ofReal ‖g‖ := fun x ↦ by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (g.norm_coe_le_norm x)
  refine zlim_lintegral_sub_tendsto_zero μ Z Z₀ hZ hZ₀ hprob htight g.continuous
    (C := (2 * ENNReal.ofReal ‖g‖) ^ 2)
    (ENNReal.pow_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top))
    (Eventually.of_forall fun N ↦ ?_)
  calc _ ≤ ∫⁻ _, (2 * ENNReal.ofReal ‖g‖) ^ 2 ∂μ N := lintegral_mono fun ω ↦ by
        gcongr
        rw [two_mul]
        exact add_le_add (hbd _) (hbd _)
    _ = _ := by simp

end IntermittentField
