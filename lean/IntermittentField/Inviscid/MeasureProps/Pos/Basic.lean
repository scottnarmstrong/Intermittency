module

public import Mathlib.MeasureTheory.VectorMeasure.Order
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Two measure-theoretic tools for the positivity clauses of Theorem 3.1(d)

* `ivpos_exists_measure`: a signed measure with nonnegative values is a finite measure, and integrals
  against it are Lebesgue integrals;
* `ivpos_ae_eq_of_lp`: an `L¹(ℙ)` limit and an a.e. limit of the same sequence agree a.e. (Fatou).
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace IntermittentField

/-- A signed measure with nonnegative values on measurable sets is a finite measure `ρ`:
`∫ᵛ f ∂•s = ∫ f ∂ρ`, and `ρ.real E = s E`. -/
theorem ivpos_exists_measure {X : Type*} [MeasurableSpace X] (s : SignedMeasure X)
    (h : ∀ E, MeasurableSet E → 0 ≤ s E) :
    ∃ ρ : Measure X, IsFiniteMeasure ρ ∧ (∀ E, MeasurableSet E → ρ.real E = s E) ∧
      ∀ f : X → ℝ, ∫ᵛ x, f x ∂•s = ∫ x, f x ∂ρ := by
  have h0 : (0 : SignedMeasure X) ≤[Set.univ] s :=
    (VectorMeasure.restrict_le_restrict_iff _ _ MeasurableSet.univ).2 fun j hj _ ↦ by simpa using h j hj
  have hs := SignedMeasure.toMeasureOfZeroLE_toSignedMeasure s h0
  refine ⟨s.toMeasureOfZeroLE Set.univ MeasurableSet.univ h0, inferInstance, fun E hE ↦ ?_, fun f ↦ ?_⟩
  · simpa using SignedMeasure.toMeasureOfZeroLE_real_apply s h0 MeasurableSet.univ hE
  · have := VectorMeasure.integral_toSignedMeasure (μ := s.toMeasureOfZeroLE Set.univ MeasurableSet.univ h0)
      (f := f)
    rw [hs] at this
    rw [← this]
    congr 1
    exact ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ by simp [mul_comm]

/-- If `A_n → B` a.e. and `A_n → Z` in `L¹(P)`, then `B = Z` a.e. -/
theorem ivpos_ae_eq_of_lp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : ℕ → Ω → ℝ}
    {B Z : Ω → ℝ} (hA : ∀ n, Measurable (A n)) (hZ : Measurable Z)
    (hB : ∀ᵐ ω ∂P, Tendsto (fun n ↦ A n ω) atTop (𝓝 (B ω)))
    (hL : Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal |A n ω - Z ω| ∂P) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, B ω = Z ω := by
  have hXm n : Measurable fun ω ↦ ENNReal.ofReal |A n ω - Z ω| :=
    (continuous_abs.measurable.comp ((hA n).sub hZ)).ennreal_ofReal
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ENNReal.ofReal |A n ω - Z ω|) atTop
      (𝓝 (ENNReal.ofReal |B ω - Z ω|)) :=
    hB.mono fun ω h ↦ (ENNReal.continuous_ofReal.tendsto _).comp
      ((continuous_abs.tendsto _).comp (h.sub_const _))
  have hYm : AEMeasurable (fun ω ↦ ENNReal.ofReal |B ω - Z ω|) P :=
    aemeasurable_of_tendsto_metrizable_ae _ (fun n ↦ (hXm n).aemeasurable) hlim
  have h1 : ∫⁻ ω, ENNReal.ofReal |B ω - Z ω| ∂P ≤ 0 :=
    calc _ = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal |A n ω - Z ω|) atTop ∂P :=
          lintegral_congr_ae (hlim.mono fun ω h ↦ h.liminf_eq.symm)
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal |A n ω - Z ω| ∂P) atTop :=
          lintegral_liminf_le' fun n ↦ (hXm n).aemeasurable
      _ = 0 := hL.liminf_eq
  filter_upwards [(lintegral_eq_zero_iff' hYm).1 (le_antisymm h1 bot_le)] with ω h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ENNReal.ofReal_eq_zero.1 h))

end IntermittentField
