module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import MatrixChaos.Common.FieldLaw.Freezing

/-! # Freezing a random field at a point measurable for the past -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MatrixChaos

private theorem randomPoint_measurable_indep_id
    {Ω F G : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace G] {P : Measure Ω}
    {A : Ω → F → G} {𝒢 : MeasurableSpace Ω}
    (hAm : ∀ y, @Measurable Ω G mΩ _ (fun ω => A ω y))
    (hind : Indep (⨆ y, MeasurableSpace.comap (fun ω => A ω y) inferInstance) 𝒢 P) :
    let mA := ⨆ y, MeasurableSpace.comap (fun ω => A ω y) inferInstance
    @Measurable Ω Ω mΩ mA id ∧ Indep (MeasurableSpace.comap id mA) 𝒢 P :=
  ⟨measurable_id'' (iSup_le fun y => (hAm y).comap_le), by
    rw [MeasurableSpace.comap_id]
    exact hind⟩

section

variable {Ω : Type*}
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- Evaluation and testing are jointly measurable for the coordinate σ-algebra
of the field. The first coordinate can carry other data alongside the point. -/
private theorem randomPoint_measurable_test {A : Ω → F → G}
    (hAc : ∀ ω, Continuous (A ω)) {B T : Type*} [MeasurableSpace B] [MeasurableSpace T]
    {point : B → F} (hp : Measurable point)
    {h : F → G → T} (hh : Measurable (Function.uncurry h)) :
    @Measurable (B × Ω) T
      (MeasurableSpace.prod inferInstance
        (⨆ y, MeasurableSpace.comap (fun ω => A ω y) inferInstance))
      inferInstance (fun p => h (point p.1) (A p.2 (point p.1))) := by
  let mA : MeasurableSpace Ω :=
    ⨆ y, MeasurableSpace.comap (fun ω => A ω y) inferInstance
  have he : @Measurable (F × Ω) G (MeasurableSpace.prod inferInstance mA)
      inferInstance (fun p => A p.2 p.1) :=
    measurable_uncurry_of_continuous_of_measurable (u := fun y ω => A ω y) hAc fun y =>
      measurable_iff_comap_le.2 (le_iSup (fun x =>
        MeasurableSpace.comap (fun ω => A ω x) inferInstance) y)
  have hp' : @Measurable (B × Ω) F (MeasurableSpace.prod inferInstance mA)
      inferInstance (fun p => point p.1) := hp.comp measurable_fst
  exact hh.comp (hp'.prodMk (he.comp (hp'.prodMk measurable_snd)))

end

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- Freezing a nonnegative test at a point and with a weight measurable for the past. -/
theorem lintegral_mul_comp_randomPoint [SecondCountableTopology G]
    {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ) {A : Ω → F → G}
    (hAc : ∀ ω, Continuous (A ω)) (hAm : ∀ y, @Measurable Ω G mΩ _ (fun ω => A ω y))
    (hind : Indep (⨆ y, MeasurableSpace.comap (fun ω => A ω y) inferInstance) 𝒢 P)
    {Y : Ω → F} (hY : Measurable[𝒢] Y) {H : Ω → ℝ≥0∞} (hH : Measurable[𝒢] H)
    {h : F → G → ℝ≥0∞} (hh : Continuous (Function.uncurry h)) :
    ∫⁻ ω, H ω * h (Y ω) (A ω (Y ω)) ∂P =
      ∫⁻ ω, H ω * ∫⁻ ω', h (Y ω) (A ω' (Y ω)) ∂P ∂P := by
  let mA : MeasurableSpace Ω :=
    ⨆ y, MeasurableSpace.comap (fun ω => A ω y) inferInstance
  obtain ⟨hid, hi⟩ := randomPoint_measurable_indep_id (mΩ := mΩ) hAm hind
  have hh' : @Measurable ((F × ℝ≥0∞) × Ω) ℝ≥0∞
      (MeasurableSpace.prod inferInstance mA) inferInstance
      (fun p => p.1.2 * h p.1.1 (A p.2 p.1.1)) :=
    (measurable_snd.comp measurable_fst).mul
      (randomPoint_measurable_test hAc measurable_fst hh.measurable)
  calc
    _ = ∫⁻ ω, ∫⁻ ω', H ω * h (Y ω) (A ω' (Y ω)) ∂P ∂P :=
      lintegral_comp_indep_eq (W := id) h𝒢 (hY.prodMk hH) hid hi hh'
    _ = _ := by
      apply lintegral_congr
      intro ω
      have hm : @Measurable Ω ℝ≥0∞ mΩ _ (fun ω' => h (Y ω) (A ω' (Y ω))) :=
        hh.measurable.comp (measurable_const.prodMk (hAm (Y ω)))
      exact lintegral_const_mul _ hm

/-- The conditional expectation of a test of a field at a point measurable for the past is
the average of the test with the point held fixed. -/
theorem condExp_comp_randomPoint
    {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ) {A : Ω → F → G}
    (hAc : ∀ ω, Continuous (A ω)) (hAm : ∀ y, @Measurable Ω G mΩ _ (fun ω => A ω y))
    (hind : Indep (⨆ y, MeasurableSpace.comap (fun ω => A ω y) inferInstance) 𝒢 P)
    {Y : Ω → F} (hY : Measurable[𝒢] Y) {h : F → G → ℝ} (hh : Continuous (Function.uncurry h))
    (hint : Integrable (fun ω => h (Y ω) (A ω (Y ω))) P) :
    P[fun ω => h (Y ω) (A ω (Y ω)) | 𝒢] =ᵐ[P]
      fun ω => ∫ ω', h (Y ω) (A ω' (Y ω)) ∂P := by
  obtain ⟨hid, hi⟩ := randomPoint_measurable_indep_id (mΩ := mΩ) hAm hind
  exact condExp_comp_indep_eq (W := id) h𝒢 hY hid hi
    (randomPoint_measurable_test hAc measurable_id hh.measurable) hint

/-- Signed freezing with a past-measurable weight and an integrable weighted test. -/
theorem integral_mul_comp_randomPoint
    {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ) {A : Ω → F → G}
    (hAc : ∀ ω, Continuous (A ω)) (hAm : ∀ y, @Measurable Ω G mΩ _ (fun ω => A ω y))
    (hind : Indep (⨆ y, MeasurableSpace.comap (fun ω => A ω y) inferInstance) 𝒢 P)
    {Y : Ω → F} (hY : Measurable[𝒢] Y) {H : Ω → ℝ} (hH : Measurable[𝒢] H)
    {h : F → G → ℝ} (hh : Continuous (Function.uncurry h))
    (hint : Integrable (fun ω => H ω * h (Y ω) (A ω (Y ω))) P) :
    ∫ ω, H ω * h (Y ω) (A ω (Y ω)) ∂P =
      ∫ ω, H ω * ∫ ω', h (Y ω) (A ω' (Y ω)) ∂P ∂P := by
  let mA : MeasurableSpace Ω :=
    ⨆ y, MeasurableSpace.comap (fun ω => A ω y) inferInstance
  obtain ⟨hid, hi⟩ := randomPoint_measurable_indep_id (mΩ := mΩ) hAm hind
  have hh' : @Measurable ((F × ℝ) × Ω) ℝ
      (MeasurableSpace.prod inferInstance mA) inferInstance
      (fun p => p.1.2 * h p.1.1 (A p.2 p.1.1)) :=
    (measurable_snd.comp measurable_fst).mul
      (randomPoint_measurable_test hAc measurable_fst hh.measurable)
  have hce := condExp_comp_indep_eq (W := id) h𝒢 (hY.prodMk hH) hid hi hh' hint
  rw [← integral_condExp h𝒢 (f := fun ω => H ω * h (Y ω) (A ω (Y ω)))]
  exact integral_congr_ae (hce.trans (Filter.Eventually.of_forall fun ω => integral_const_mul _ _))

end MatrixChaos
