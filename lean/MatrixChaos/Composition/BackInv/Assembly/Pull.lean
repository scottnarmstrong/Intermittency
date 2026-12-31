module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! # A weighted conditional bound at the level of lower integrals

If `0 ≤ f` is integrable with `E[f | 𝒢] ≤ c` almost surely and `H ≥ 0` is `𝒢`-measurable, then
`∫⁻ H f ≤ c ∫⁻ H`. The weight `H` need not be integrable: it is truncated and the
monotone convergence theorem is applied.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MatrixChaos

theorem lintegral_mul_ofReal_le_of_condExp_le {Ω : Type*} {𝒢 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] (h𝒢 : 𝒢 ≤ mΩ)
    {H : Ω → ℝ≥0∞} (hH : Measurable[𝒢] H) {f : Ω → ℝ} (hf0 : 0 ≤ f) (hfi : Integrable f P)
    {c : ℝ} (hc : P[f | 𝒢] ≤ᵐ[P] fun _ => c) :
    ∫⁻ ω, H ω * ENNReal.ofReal (f ω) ∂P ≤ ENNReal.ofReal c * ∫⁻ ω, H ω ∂P := by
  have hpt (ω : Ω) : H ω * ENNReal.ofReal (f ω) =
      ⨆ n : ℕ, min (H ω) n * ENNReal.ofReal (f ω) := by
    rw [← ENNReal.iSup_mul]
    congr 1
    have := inf_iSup_eq (H ω) (fun n : ℕ => (n : ℝ≥0∞))
    rw [ENNReal.iSup_natCast, inf_top_eq] at this
    exact this
  have hmeas (n : ℕ) : AEMeasurable (fun ω => min (H ω) n * ENNReal.ofReal (f ω)) P :=
    ((((hH.min measurable_const).mono h𝒢 le_rfl)).aemeasurable).mul
      hfi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  simp_rw [hpt]
  rw [lintegral_iSup' hmeas (Filter.Eventually.of_forall fun ω n m hnm => by
      dsimp only; gcongr)]
  refine iSup_le fun n => ?_
  set h : Ω → ℝ := fun ω => (min (H ω) n).toReal with hh
  have hhm : StronglyMeasurable[𝒢] h := (hH.min measurable_const).ennreal_toReal.stronglyMeasurable
  have hh0 : ∀ ω, 0 ≤ h ω := fun ω => ENNReal.toReal_nonneg
  have hhb : ∀ ω, h ω ≤ n := fun ω => by
    have : min (H ω) n ≤ n := min_le_right _ _
    simpa [hh] using ENNReal.toReal_mono (by simp) this
  have hhi : Integrable (fun ω => h ω * f ω) P := by
    refine hfi.bdd_mul (hhm.mono h𝒢).aestronglyMeasurable (c := n)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (hh0 ω)]; exact hhb ω
  have hhI : Integrable h P := by
    refine (integrable_const (n : ℝ)).mono' (hhm.mono h𝒢).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (hh0 ω)]; exact hhb ω
  have hterm (ω : Ω) : min (H ω) n * ENNReal.ofReal (f ω) = ENNReal.ofReal (h ω * f ω) := by
    rw [ENNReal.ofReal_mul (hh0 ω), hh, ENNReal.ofReal_toReal (by simp)]
  simp_rw [hterm]
  rw [← ofReal_integral_eq_lintegral_ofReal hhi (Filter.Eventually.of_forall fun ω =>
    mul_nonneg (hh0 ω) (hf0 ω))]
  have hpull := condExp_mul_of_stronglyMeasurable_left (μ := P) hhm hhi hfi
  have hc0 : ∫ ω, h ω * f ω ∂P ≤ c * ∫ ω, h ω ∂P := by
    calc ∫ ω, h ω * f ω ∂P = ∫ ω, (P[fun ω => h ω * f ω | 𝒢]) ω ∂P :=
          (integral_condExp h𝒢).symm
      _ ≤ ∫ ω, c * h ω ∂P := by
          refine integral_mono_ae integrable_condExp (hhI.const_mul c) ?_
          filter_upwards [hpull, hc] with ω h1 h2
          have h1' : (P[fun ω => h ω * f ω | 𝒢]) ω = h ω * (P[f | 𝒢]) ω := h1
          rw [h1']
          nlinarith [hh0 ω]
      _ = _ := integral_const_mul _ _
  refine (ENNReal.ofReal_le_ofReal hc0).trans ?_
  rw [ENNReal.ofReal_mul' (integral_nonneg hh0)]
  gcongr
  rw [ofReal_integral_eq_lintegral_ofReal hhI (Filter.Eventually.of_forall hh0)]
  exact lintegral_mono fun ω => by
    rw [hh, ENNReal.ofReal_toReal (by simp)]; exact min_le_left _ _

/-- From a `∫⁻` moment bound to integrability and the Bochner bound, for any normed target. -/
theorem integrable_norm_pow_of_lintegral_le {Ω F : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup F] {X : Ω → F} (hX : AEStronglyMeasurable X P) {p : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∫⁻ ω, ‖X ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal c) :
    Integrable (fun ω => ‖X ω‖ ^ p) P ∧ ∫ ω, ‖X ω‖ ^ p ∂P ≤ c := by
  have hi : Integrable (fun ω => ‖X ω‖ ^ p) P := by
    refine ⟨(hX.norm.pow p), ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    refine lt_of_le_of_lt (le_of_eq ?_) (h.trans_lt ENNReal.ofReal_lt_top)
    exact lintegral_congr fun ω => by simp [enorm_pow]
  refine ⟨hi, ?_⟩
  have := ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun ω => by positivity)
  rw [← ENNReal.ofReal_le_ofReal_iff hc, this]
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- From a conditional bound to the integral bound. -/
theorem integral_le_of_condExp_le {Ω : Type*} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (h𝒢 : 𝒢 ≤ mΩ) {f : Ω → ℝ}
    {c : ℝ} (h : P[f | 𝒢] ≤ᵐ[P] fun _ => c) : ∫ ω, f ω ∂P ≤ c := by
  rw [← integral_condExp h𝒢 (f := f)]
  simpa using integral_mono_ae integrable_condExp (integrable_const c) h

end MatrixChaos
