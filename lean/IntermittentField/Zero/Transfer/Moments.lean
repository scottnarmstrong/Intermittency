module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Transfer of limits: closeness in probability, tightness, and expectations

Elementary passages used by the transfer theorems: `L¹`-closeness gives closeness in probability
(Markov), a bounded first moment gives tightness (Markov), and `L¹`-close integrands have
asymptotically equal expectations.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace IntermittentField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]

/-- The expectations of `L¹`-close integrands have the same limit. -/
theorem zlim_tendsto_integral_of_lintegral_sub {μ : ∀ N, Measure (Ω N)} {f f₀ : ∀ N, Ω N → ℝ}
    {l : ℝ} (hf : ∀ᶠ N in atTop, Integrable (f N) (μ N))
    (hf₀ : ∀ᶠ N in atTop, Integrable (f₀ N) (μ N))
    (hd : Tendsto (fun N ↦ ∫⁻ ω, ‖f N ω - f₀ N ω‖ₑ ∂μ N) atTop (𝓝 0))
    (hl : Tendsto (fun N ↦ ∫ ω, f N ω ∂μ N) atTop (𝓝 l)) :
    Tendsto (fun N ↦ ∫ ω, f₀ N ω ∂μ N) atTop (𝓝 l) := by
  have h0 : Tendsto (fun N ↦ (∫⁻ ω, ‖f N ω - f₀ N ω‖ₑ ∂μ N).toReal) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hd
    rw [ENNReal.toReal_zero] at h
    exact h
  have h1 : Tendsto (fun N ↦ dist (∫ ω, f₀ N ω ∂μ N) (∫ ω, f N ω ∂μ N)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ h0
    filter_upwards [hf, hf₀] with N h h₀
    simpa [edist_eq_enorm_sub, enorm_sub_rev] using dist_integral_le_lintegral_edist h₀ h
  have h2 : Tendsto (fun N ↦ (∫ ω, f₀ N ω ∂μ N) - ∫ ω, f N ω ∂μ N) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (by simpa only [dist_eq_norm] using h1)
  simpa using h2.add hl

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **Tightness from a bounded first moment** (Markov). -/
theorem zlim_tight_of_lintegral_le {μ : ∀ N, Measure (Ω N)} {Z : ∀ N, Ω N → E}
    (hZ : ∀ᶠ N in atTop, AEMeasurable (Z N) (μ N)) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ∀ᶠ N in atTop, ∫⁻ ω, ‖Z N ω‖ₑ ∂μ N ≤ C) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᶠ N in atTop, μ N {ω | R < ‖Z N ω‖} ≤ ENNReal.ofReal ε := by
  intro ε hε
  have hR : 0 < C.toReal / ε + 1 := by positivity
  refine ⟨C.toReal / ε + 1, ?_⟩
  filter_upwards [hZ, h] with N hZN hN
  have hsub : {ω | C.toReal / ε + 1 < ‖Z N ω‖} ⊆
      {ω | ENNReal.ofReal (C.toReal / ε + 1) ≤ ‖Z N ω‖ₑ} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hω)
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hZN.enorm
    (by simpa using hR) ENNReal.ofReal_ne_top).trans ?_)
  refine ENNReal.div_le_of_le_mul ?_
  calc ∫⁻ ω, ‖Z N ω‖ₑ ∂μ N ≤ C := hN
    _ = ENNReal.ofReal C.toReal := (ENNReal.ofReal_toReal hC).symm
    _ ≤ ENNReal.ofReal ε * ENNReal.ofReal (C.toReal / ε + 1) := by
        rw [← ENNReal.ofReal_mul hε.le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_add, mul_div_cancel₀ _ hε.ne']
        linarith

/-- **`L¹`-closeness implies closeness in probability** (Markov). -/
theorem zlim_tendsto_measure_of_lintegral {μ : ∀ N, Measure (Ω N)} {Z Z₀ : ∀ N, Ω N → E}
    (hZ : ∀ᶠ N in atTop, AEMeasurable (Z N) (μ N))
    (hZ₀ : ∀ᶠ N in atTop, AEMeasurable (Z₀ N) (μ N))
    (hd : Tendsto (fun N ↦ ∫⁻ ω, ‖Z N ω - Z₀ N ω‖ₑ ∂μ N) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N ↦ μ N {ω | ε ≤ ‖Z N ω - Z₀ N ω‖}) atTop (𝓝 0) := by
  have hε' : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
  have hlim : Tendsto (fun N ↦ (∫⁻ ω, ‖Z N ω - Z₀ N ω‖ₑ ∂μ N) * (ENNReal.ofReal ε)⁻¹)
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hd (Or.inr (ENNReal.inv_ne_top.2 hε'))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hZ, hZ₀] with N hZN hZ₀N
  have hsub : {ω | ε ≤ ‖Z N ω - Z₀ N ω‖} ⊆
      {ω | ENNReal.ofReal ε ≤ ‖Z N ω - Z₀ N ω‖ₑ} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hω
  refine (measure_mono hsub).trans ?_
  rw [← div_eq_mul_inv]
  exact meas_ge_le_lintegral_div (hZN.sub hZ₀N).enorm hε' ENNReal.ofReal_ne_top

end IntermittentField
