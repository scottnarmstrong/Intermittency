module

public import IntermittentField.Zero.Transfer.Moments
public import IntermittentField.Zero.Transfer.Core
public import IntermittentField.Zero.Transfer.Growth
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Transfer of limits for continuous functions of polynomial growth (09:5–6)

`zlim_tendsto_of_moment_close`: if `Z N - Z₀ N → 0` in every `L^q` and `E g(Z N)` converges for every
continuous `g` of polynomial growth, then `g (Z₀ N)` is eventually integrable and
`E g(Z₀ N)` has the same limit.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace IntermittentField

/-- `Z N` is bounded in every `L^r` when the expectations of `‖Z N‖ ^ r` converge. -/
private lemma moment_le {E : Type*} [NormedAddCommGroup E] {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {Z : ∀ N, Ω N → E} {r : ℝ} (hr : 0 ≤ r)
    (hi : ∀ᶠ N in atTop, Integrable (fun ω ↦ ‖Z N ω‖ ^ r) (μ N)) {l : ℝ}
    (hl : Tendsto (fun N ↦ ∫ ω, ‖Z N ω‖ ^ r ∂μ N) atTop (𝓝 l)) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ᶠ N in atTop, ∫⁻ ω, ‖Z N ω‖ₑ ^ r ∂μ N ≤ M := by
  refine ⟨ENNReal.ofReal (l + 1), ENNReal.ofReal_ne_top, ?_⟩
  filter_upwards [hi, hl.eventually (Iio_mem_nhds (lt_add_one l))] with N hN hN'
  have : ∫⁻ ω, ‖Z N ω‖ₑ ^ r ∂μ N = ENNReal.ofReal (∫ ω, ‖Z N ω‖ ^ r ∂μ N) := by
    rw [ofReal_integral_eq_lintegral_ofReal hN (Eventually.of_forall fun ω ↦
      Real.rpow_nonneg (norm_nonneg _) _)]
    refine lintegral_congr fun ω ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr]
  rw [this]
  exact ENNReal.ofReal_le_ofReal hN'.le

/-- `E ‖Z N‖` converges when `E g(Z N)` converges for the polynomially bounded `g = ‖·‖`: so `Z N` is
bounded in `L¹` and `Z N` is tight (09:5, "so it is bounded in every `L^q`"). -/
theorem zlim_tight_of_hlim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (μ : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (μ N)] (Z : ∀ N, Ω N → E)
    (hZ : ∀ᶠ N in atTop, AEMeasurable (Z N) (μ N)) (L : (E → ℝ) → ℝ)
    (hlim : ∀ g : E → ℝ, Continuous g → (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
      (∀ᶠ N in atTop, Integrable (fun ω ↦ g (Z N ω)) (μ N)) ∧
        Tendsto (fun N ↦ ∫ ω, g (Z N ω) ∂μ N) atTop (𝓝 (L g))) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᶠ N in atTop, μ N {ω | R < ‖Z N ω‖} ≤ ENNReal.ofReal ε := by
  have h := hlim (fun x ↦ ‖x‖ ^ (1 : ℝ)) (continuous_norm.rpow_const fun _ ↦ Or.inr zero_le_one)
    ⟨1, 1, fun x ↦ by rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; linarith⟩
  obtain ⟨M, hM, hMN⟩ := moment_le zero_le_one h.1 h.2
  exact zlim_tight_of_lintegral_le hZ hM (by simpa using hMN)

/-- `L^q`-closeness for `q = 1` gives closeness in probability. -/
theorem zlim_prob_of_hclose {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (μ : ∀ N, Measure (Ω N))
    (Z Z₀ : ∀ N, Ω N → E) (hZ : ∀ᶠ N in atTop, AEMeasurable (Z N) (μ N))
    (hZ₀ : ∀ᶠ N in atTop, AEMeasurable (Z₀ N) (μ N))
    (hclose : ∀ q : ℝ, 1 ≤ q →
      Tendsto (fun N ↦ ∫⁻ ω, ‖Z N ω - Z₀ N ω‖ₑ ^ q ∂μ N) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ μ N {ω | ε ≤ ‖Z N ω - Z₀ N ω‖}) atTop (𝓝 0) :=
  zlim_tendsto_measure_of_lintegral hZ hZ₀ (by simpa using hclose 1 le_rfl)

/-- **Transfer of limits along `L^q`-close arrays** (09:4–6). -/
theorem zlim_tendsto_of_moment_close {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (μ : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (μ N)] (Z Z₀ : ∀ N, Ω N → E)
    (hZ : ∀ᶠ N in atTop, AEMeasurable (Z N) (μ N))
    (hZ₀ : ∀ᶠ N in atTop, AEMeasurable (Z₀ N) (μ N))
    (hclose : ∀ q : ℝ, 1 ≤ q →
      Tendsto (fun N ↦ ∫⁻ ω, ‖Z N ω - Z₀ N ω‖ₑ ^ q ∂μ N) atTop (𝓝 0))
    (L : (E → ℝ) → ℝ)
    (hlim : ∀ g : E → ℝ, Continuous g → (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
      (∀ᶠ N in atTop, Integrable (fun ω ↦ g (Z N ω)) (μ N)) ∧
        Tendsto (fun N ↦ ∫ ω, g (Z N ω) ∂μ N) atTop (𝓝 (L g))) :
    ∀ g : E → ℝ, Continuous g → (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
      (∀ᶠ N in atTop, Integrable (fun ω ↦ g (Z₀ N ω)) (μ N)) ∧
        Tendsto (fun N ↦ ∫ ω, g (Z₀ N ω) ∂μ N) atTop (𝓝 (L g)) := by
  intro g hg hgrowth
  obtain ⟨C, p, hC0, hp1, hb⟩ := zlim_exists_growth hg hgrowth
  -- moments of `Z N`
  have hmom : ∀ r : ℝ, 0 ≤ r → ∃ M : ℝ≥0∞, M ≠ ⊤ ∧
      ∀ᶠ N in atTop, ∫⁻ ω, ‖Z N ω‖ₑ ^ r ∂μ N ≤ M := fun r hr ↦ by
    have h := hlim (fun x ↦ ‖x‖ ^ r) (continuous_norm.rpow_const fun _ ↦ Or.inr hr)
      ⟨1, r, fun x ↦ by
        rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; linarith⟩
    exact moment_le hr h.1 h.2
  obtain ⟨M₂, hM₂, hM₂N⟩ := hmom (2 * p) (by linarith)
  have hq2 := ENNReal.tendsto_nhds_zero.1 (hclose (2 * p) (by linarith)) 1 one_pos
  have hprob := zlim_prob_of_hclose μ Z Z₀ hZ hZ₀ hclose
  have htight := zlim_tight_of_hlim μ Z hZ L hlim
  have hs1 : 1 ≤ 2 * p := by linarith
  -- moments of `Z₀ N`
  have hZ₀mom : ∀ᶠ N in atTop, ∫⁻ ω, ‖Z₀ N ω‖ₑ ^ (2 * p) ∂μ N ≤ 2 ^ (2 * p - 1) * (M₂ + 1) := by
    filter_upwards [hZ, hZ₀, hM₂N, hq2] with N hZN hZ₀N h2 h3
    have hA : AEMeasurable (fun ω ↦ ‖Z N ω‖ₑ ^ (2 * p)) (μ N) := hZN.enorm.pow_const _
    have hB : AEMeasurable (fun ω ↦ ‖Z N ω - Z₀ N ω‖ₑ ^ (2 * p)) (μ N) :=
      (hZN.sub hZ₀N).enorm.pow_const _
    calc ∫⁻ ω, ‖Z₀ N ω‖ₑ ^ (2 * p) ∂μ N
        ≤ ∫⁻ ω, 2 ^ (2 * p - 1) * (‖Z N ω‖ₑ ^ (2 * p) + ‖Z N ω - Z₀ N ω‖ₑ ^ (2 * p)) ∂μ N :=
          lintegral_mono fun ω ↦ by
            have h : ‖Z₀ N ω‖ₑ ≤ ‖Z N ω‖ₑ + ‖Z N ω - Z₀ N ω‖ₑ := by
              calc ‖Z₀ N ω‖ₑ = ‖Z N ω - (Z N ω - Z₀ N ω)‖ₑ := by rw [sub_sub_cancel]
                _ ≤ _ := enorm_sub_le
            exact (ENNReal.rpow_le_rpow h (by linarith)).trans
              (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hs1)
      _ = 2 ^ (2 * p - 1) * (∫⁻ ω, ‖Z N ω‖ₑ ^ (2 * p) ∂μ N +
            ∫⁻ ω, ‖Z N ω - Z₀ N ω‖ₑ ^ (2 * p) ∂μ N) := by
          have hAB : AEMeasurable (fun ω ↦ ‖Z N ω‖ₑ ^ (2 * p) + ‖Z N ω - Z₀ N ω‖ₑ ^ (2 * p)) (μ N) :=
            hA.add hB
          rw [lintegral_const_mul'' _ hAB, lintegral_add_left' hA]
      _ ≤ _ := by gcongr
  -- the `L²` bound on `g (Z N)` and `g (Z₀ N)`
  have hL2 : ∀ᶠ N in atTop, ∫⁻ ω, (‖g (Z N ω)‖ₑ + ‖g (Z₀ N ω)‖ₑ) ^ 2 ∂μ N ≤
      ENNReal.ofReal (4 * C ^ 2) * (2 + M₂ + 2 ^ (2 * p - 1) * (M₂ + 1)) := by
    filter_upwards [hZ, hZ₀, hM₂N, hZ₀mom] with N hZN hZ₀N h2 h3
    have hu : AEMeasurable (fun ω ↦ ‖Z N ω‖ₑ ^ (2 * p)) (μ N) := hZN.enorm.pow_const _
    have hv : AEMeasurable (fun ω ↦ ‖Z₀ N ω‖ₑ ^ (2 * p)) (μ N) := hZ₀N.enorm.pow_const _
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal (4 * C ^ 2) *
            (2 + ‖Z N ω‖ₑ ^ (2 * p) + ‖Z₀ N ω‖ₑ ^ (2 * p)) ∂μ N :=
          lintegral_mono fun ω ↦ zlim_enorm_add_sq_le (by linarith) hb _ _
      _ = ENNReal.ofReal (4 * C ^ 2) * (2 + ∫⁻ ω, ‖Z N ω‖ₑ ^ (2 * p) ∂μ N +
            ∫⁻ ω, ‖Z₀ N ω‖ₑ ^ (2 * p) ∂μ N) := by
          have hw : AEMeasurable (fun ω ↦ 2 + ‖Z N ω‖ₑ ^ (2 * p) + ‖Z₀ N ω‖ₑ ^ (2 * p))
              (μ N) := (aemeasurable_const.add hu).add hv
          rw [lintegral_const_mul'' _ hw,
            lintegral_add_right' _ hv, lintegral_add_right' _ hu, lintegral_const, measure_univ,
            mul_one]
      _ ≤ _ := by gcongr
  have hD := zlim_lintegral_sub_tendsto_zero μ Z Z₀ hZ hZ₀ hprob htight hg
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.add_ne_top.2 ⟨ENNReal.ofNat_ne_top, hM₂⟩, ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)
        (ENNReal.add_ne_top.2 ⟨hM₂, ENNReal.one_ne_top⟩)⟩)) hL2
  have hint := (hlim g hg hgrowth).1
  have hDfin : ∀ᶠ N in atTop, ∫⁻ ω, ‖g (Z N ω) - g (Z₀ N ω)‖ₑ ∂μ N < ⊤ :=
    hD.eventually (Iio_mem_nhds ENNReal.zero_lt_top)
  have hint₀ : ∀ᶠ N in atTop, Integrable (fun ω ↦ g (Z₀ N ω)) (μ N) := by
    filter_upwards [hint, hDfin, hZ, hZ₀] with N h1 h2 hZN hZ₀N
    have : Integrable (fun ω ↦ g (Z N ω) - g (Z₀ N ω)) (μ N) :=
      ⟨(hg.measurable.comp_aemeasurable hZN).aestronglyMeasurable.sub
        (hg.measurable.comp_aemeasurable hZ₀N).aestronglyMeasurable, h2⟩
    convert h1.sub this using 1
    ext ω
    simp
  exact ⟨hint₀, zlim_tendsto_integral_of_lintegral_sub hint hint₀ hD (hlim g hg hgrowth).2⟩

end IntermittentField
