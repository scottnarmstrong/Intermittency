module

public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import MatrixChaos.Common.RandomPoint.Freezing

/-! # Conditional bounds for random fields at past-measurable points

The consequences of freezing (`Common/RandomPoint`) used by the moment recursions of the Euler
compositions (`sections/07-pf-composition.tex:3`). A quantity `ξ` is bounded by `W` conditionally on
`𝒢` when `∫⁻ H ξ ≤ ∫⁻ H W` for every `𝒢`-measurable `H ≥ 0`; this form passes through products with
past-measurable factors and through sums.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MatrixChaos

variable {Ω : Type*} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [MeasurableSpace G] [BorelSpace G]
variable {A : Ω → F → G}

omit [NormedSpace ℝ G] in
/-- Moments of an independent field at a past-measurable point, from the moments at fixed
points. -/
theorem randomPoint_lintegral_enorm_pow_le [SecondCountableTopology G] (h𝒢 : 𝒢 ≤ mΩ)
    (hAc : ∀ ω, Continuous (A ω)) (hAm : ∀ y, Measurable fun ω => A ω y)
    (hind : Indep (⨆ y, MeasurableSpace.comap (fun ω => A ω y) inferInstance) 𝒢 P)
    {m : ℕ} {w : F → ℝ≥0∞} (hw : ∀ y, ∫⁻ ω, ‖A ω y‖ₑ ^ m ∂P ≤ w y)
    {Y : Ω → F} (hY : Measurable[𝒢] Y) {H : Ω → ℝ≥0∞} (hH : Measurable[𝒢] H) :
    ∫⁻ ω, H ω * ‖A ω (Y ω)‖ₑ ^ m ∂P ≤ ∫⁻ ω, H ω * w (Y ω) ∂P := by
  have key := lintegral_mul_comp_randomPoint (P := P) h𝒢 hAc hAm hind hY hH
    (h := fun _ g => ‖g‖ₑ ^ m)
    ((ENNReal.continuous_pow m).comp (continuous_enorm.comp continuous_snd))
  rw [key]
  exact lintegral_mono fun ω => mul_le_mul_right (hw _) _

/-- A linear functional, chosen by the past, of a centred independent field has vanishing
conditional expectation. -/
theorem randomPoint_condExp_clm_eq_zero [CompleteSpace G] (h𝒢 : 𝒢 ≤ mΩ)
    (hAc : ∀ ω, Continuous (A ω)) (hAm : ∀ y, Measurable fun ω => A ω y)
    (hind : Indep (⨆ y, MeasurableSpace.comap (fun ω => A ω y) inferInstance) 𝒢 P)
    (hA : ∀ y, Integrable (fun ω => A ω y) P) (h0 : ∀ y, ∫ ω, A ω y ∂P = 0)
    {Y : Ω → F} (hY : Measurable[𝒢] Y) {h : F → G →L[ℝ] ℝ} (hh : Continuous h)
    (hint : Integrable (fun ω => h (Y ω) (A ω (Y ω))) P) :
    P[fun ω => h (Y ω) (A ω (Y ω)) | 𝒢] =ᵐ[P] 0 := by
  refine (condExp_comp_randomPoint (P := P) h𝒢 hAc hAm hind hY (h := fun y g => h y g)
    ((hh.comp continuous_fst).clm_apply continuous_snd) hint).trans (.of_forall fun ω => ?_)
  simp only [Pi.zero_apply]
  rw [ContinuousLinearMap.integral_comp_comm _ (hA _), h0, map_zero]

/-- The conditional moment bound of an increment `ξ ≤ B (J₁ z₁ + J₂ z₂)`: if the `J_i^m` are
conditionally bounded by `c δ W_i` and `W₁ z₁^m + W₂ z₂^m ≤ S`, then `ξ^m` is conditionally bounded
by `(2B)^q c δ S`, for `m ≤ q`. -/
theorem flowMoment_lintegral_le {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (h𝒢 : 𝒢 ≤ mΩ) {m q : ℕ} (hmq : m ≤ q) {B c δ : ℝ} (hB : 1 ≤ B) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    {ξ J₁ J₂ z₁ z₂ W₁ W₂ S H : Ω → ℝ≥0∞}
    (hle : ∀ ω, ξ ω ≤ ENNReal.ofReal B * (J₁ ω * z₁ ω + J₂ ω * z₂ ω))
    (hJ₁m : Measurable J₁) (hJ₂m : Measurable J₂)
    (hz₁ : Measurable[𝒢] z₁) (hz₂ : Measurable[𝒢] z₂)
    (hW₁ : Measurable[𝒢] W₁) (hW₂ : Measurable[𝒢] W₂) (hH : Measurable[𝒢] H)
    (hJ₁ : ∀ H' : Ω → ℝ≥0∞, Measurable[𝒢] H' →
      ∫⁻ ω, H' ω * J₁ ω ^ m ∂P ≤ ∫⁻ ω, H' ω * (ENNReal.ofReal (c * δ) * W₁ ω) ∂P)
    (hJ₂ : ∀ H' : Ω → ℝ≥0∞, Measurable[𝒢] H' →
      ∫⁻ ω, H' ω * J₂ ω ^ m ∂P ≤ ∫⁻ ω, H' ω * (ENNReal.ofReal (c * δ) * W₂ ω) ∂P)
    (hS : ∀ ω, W₁ ω * z₁ ω ^ m + W₂ ω * z₂ ω ^ m ≤ S ω) :
    ∫⁻ ω, H ω * ξ ω ^ m ∂P ≤
      ∫⁻ ω, H ω * (ENNReal.ofReal ((2 * B) ^ q * c * δ) * S ω) ∂P := by
  have hz₁' : Measurable z₁ := hz₁.mono h𝒢 le_rfl
  have hz₂' : Measurable z₂ := hz₂.mono h𝒢 le_rfl
  have hW₁' : Measurable W₁ := hW₁.mono h𝒢 le_rfl
  have hW₂' : Measurable W₂ := hW₂.mono h𝒢 le_rfl
  have hH' : Measurable H := hH.mono h𝒢 le_rfl
  have hpt : ∀ ω, H ω * ξ ω ^ m ≤ (2 * ENNReal.ofReal B) ^ m *
      (H ω * z₁ ω ^ m * J₁ ω ^ m + H ω * z₂ ω ^ m * J₂ ω ^ m) := fun ω => by
    calc H ω * ξ ω ^ m ≤ H ω * (ENNReal.ofReal B * (J₁ ω * z₁ ω + J₂ ω * z₂ ω)) ^ m := by
          gcongr
          exact hle ω
      _ ≤ H ω * (ENNReal.ofReal B ^ m * (2 ^ m * ((J₁ ω * z₁ ω) ^ m + (J₂ ω * z₂ ω) ^ m))) := by
          rw [mul_pow]
          gcongr
          have hmax : ∀ a e : ℝ≥0∞, (a + e) ^ m ≤ 2 ^ m * (a ^ m + e ^ m) := fun a e => by
            rcases le_total a e with h | h
            · calc (a + e) ^ m ≤ (2 * e) ^ m := by rw [two_mul]; gcongr
                _ ≤ _ := by rw [mul_pow]; gcongr; exact le_add_self
            · calc (a + e) ^ m ≤ (2 * a) ^ m := by rw [two_mul]; gcongr
                _ ≤ _ := by rw [mul_pow]; gcongr; exact le_self_add
          exact hmax _ _
      _ = _ := by ring
  have hterm : ∀ (J z W : Ω → ℝ≥0∞), Measurable[𝒢] z →
      (∀ H' : Ω → ℝ≥0∞, Measurable[𝒢] H' →
        ∫⁻ ω, H' ω * J ω ^ m ∂P ≤ ∫⁻ ω, H' ω * (ENNReal.ofReal (c * δ) * W ω) ∂P) →
      ∫⁻ ω, H ω * z ω ^ m * J ω ^ m ∂P ≤
        ∫⁻ ω, H ω * (ENNReal.ofReal (c * δ) * (W ω * z ω ^ m)) ∂P :=
    fun J z W hz hJ => (hJ _ (hH.fun_mul (hz.pow_const m))).trans_eq
      (lintegral_congr fun ω => by ring)
  have hm₁ : Measurable fun ω => H ω * z₁ ω ^ m * J₁ ω ^ m :=
    (hH'.mul (hz₁'.pow_const m)).mul (hJ₁m.pow_const m)
  have hm₂ : Measurable fun ω => H ω * (ENNReal.ofReal (c * δ) * (W₁ ω * z₁ ω ^ m)) :=
    hH'.mul ((hW₁'.mul (hz₁'.pow_const m)).const_mul (ENNReal.ofReal (c * δ)))
  have hm : Measurable fun ω => H ω * z₁ ω ^ m * J₁ ω ^ m + H ω * z₂ ω ^ m * J₂ ω ^ m :=
    hm₁.add ((hH'.mul (hz₂'.pow_const m)).mul (hJ₂m.pow_const m))
  have hm' : Measurable fun ω =>
      H ω * (ENNReal.ofReal (c * δ) * (W₁ ω * z₁ ω ^ m)) +
        H ω * (ENNReal.ofReal (c * δ) * (W₂ ω * z₂ ω ^ m)) :=
    hm₂.add (hH'.mul ((hW₂'.mul (hz₂'.pow_const m)).const_mul (ENNReal.ofReal (c * δ))))
  have h2B : (1 : ℝ) ≤ 2 * B := by linarith
  have hconst : (2 * ENNReal.ofReal B) ^ m * ENNReal.ofReal (c * δ) ≤
      ENNReal.ofReal ((2 * B) ^ q * c * δ) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_pow (zero_le_one.trans h2B),
      ← ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans h2B) m), mul_assoc _ c]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h2B hmq) (mul_nonneg hc hδ))
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul _ hm, lintegral_add_left hm₁]
  refine (mul_le_mul_right (add_le_add (hterm J₁ z₁ W₁ hz₁ hJ₁)
    (hterm J₂ z₂ W₂ hz₂ hJ₂)) _).trans ?_
  rw [← lintegral_add_left hm₂, ← lintegral_const_mul _ hm']
  refine lintegral_mono fun ω => ?_
  calc (2 * ENNReal.ofReal B) ^ m * (H ω * (ENNReal.ofReal (c * δ) * (W₁ ω * z₁ ω ^ m)) +
          H ω * (ENNReal.ofReal (c * δ) * (W₂ ω * z₂ ω ^ m)))
      = H ω * ((2 * ENNReal.ofReal B) ^ m * ENNReal.ofReal (c * δ) *
          (W₁ ω * z₁ ω ^ m + W₂ ω * z₂ ω ^ m)) := by ring
    _ ≤ _ := mul_le_mul_right (mul_le_mul' hconst (hS ω)) _

end MatrixChaos
