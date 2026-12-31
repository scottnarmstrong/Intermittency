module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # The conditional (L^q) norm

AZ 13:265. The norm is allowed to be infinite, so it remains meaningful for variables
whose conditional moments have yet to be bounded.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : @Measure Ω mΩ} {G : MeasurableSpace Ω}

/-- The conditional power mean of a nonnegative random variable. For a signed or vector
variable, the input is its extended norm. -/
@[expose] noncomputable def foCondNorm (G : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (q : ℝ)
    (X : Ω → ℝ≥0∞) : Ω → ℝ≥0∞ :=
  fun ω ↦ μ⁻[fun ω' ↦ X ω' ^ q | G] ω ^ (1 / q)

theorem measurable_foCondNorm (G : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (q : ℝ)
    (X : Ω → ℝ≥0∞) : Measurable[G] (@foCondNorm Ω mΩ G μ q X) :=
  (measurable_condLExp _ _ _).pow_const _

theorem foCondNorm_mono {q : ℝ} (hq : 0 ≤ q) {X Y : Ω → ℝ≥0∞}
    (h : X ≤ᵐ[μ] Y) : @foCondNorm Ω mΩ G μ q X ≤ᵐ[μ] @foCondNorm Ω mΩ G μ q Y := by
  filter_upwards [condLExp_mono (mΩ := G) (h.mono fun _ he ↦ ENNReal.rpow_le_rpow he hq)]
    with ω hω
  exact ENNReal.rpow_le_rpow hω (one_div_nonneg.mpr hq)

private theorem eLpNorm_power_mean {A : Type*} [MeasurableSpace A] {ν : Measure A}
    {X : A → ℝ≥0∞} (hX : AEMeasurable X ν) {q : ℝ} (hq : 0 < q) :
    eLpNorm X (ENNReal.ofReal q) ν = (∫⁻ ω, X ω ^ q ∂ν) ^ (1 / q) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hq]) ENNReal.ofReal_ne_top
    hX.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]
  simp only [enorm_eq_self]

/-- Integrating the conditional norm is bounded by the ordinary (L^q) norm (AZ 13:285). -/
theorem lintegral_foCondNorm_le [IsProbabilityMeasure μ] (hG : G ≤ mΩ)
    {q : ℝ} (hq : 1 ≤ q) {X : Ω → ℝ≥0∞} (hX : AEMeasurable X μ) :
    ∫⁻ ω, @foCondNorm Ω mΩ G μ q X ω ∂μ ≤ eLpNorm X (ENNReal.ofReal q) μ := by
  have h := (@measurable_foCondNorm Ω mΩ G μ q X).mono hG le_rfl
  have hq0 := zero_lt_one.trans_le hq
  rw [← show eLpNorm (@foCondNorm Ω mΩ G μ q X) 1 μ = ∫⁻ ω, @foCondNorm Ω mΩ G μ q X ω ∂μ by
    simpa only [enorm_eq_self] using eLpNorm_one_eq_lintegral_enorm h.aestronglyMeasurable]
  refine (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.one_le_ofReal.2 hq)).trans_eq ?_
  rw [@eLpNorm_power_mean Ω mΩ μ _ h.aemeasurable q hq0,
    @eLpNorm_power_mean Ω mΩ μ _ hX q hq0]
  simp only [foCondNorm, one_div, ENNReal.rpow_inv_rpow hq0.ne', lintegral_condLExp hG]

private theorem condLExp_comp_condDistrib {B : Type*} [MeasurableSpace B] [StandardBorelSpace B]
    [Nonempty B] [IsFiniteMeasure μ] (hG : G ≤ mΩ)
    {Y : Ω → B} (hY : @Measurable Ω B mΩ _ Y) {f : B → ℝ≥0∞} (hf : Measurable f) :
    μ⁻[f ∘ Y | G] =ᵐ[μ] fun ω ↦ ∫⁻ z, f z ∂(@condDistrib Ω Ω B _ _ _ _ G Y id μ _ ω) := by
  let κ := @condDistrib Ω Ω B _ _ _ _ G Y id μ _
  have hid : @Measurable Ω Ω mΩ G id := @measurable_id'' Ω G mΩ hG
  refine (ae_eq_condLExp hG μ _ (hf.lintegral_kernel (κ := κ)) fun s hs ↦ ?_).symm
  have h := @compProd_map_condDistrib Ω Ω B _ _ _ mΩ μ _ id Y G hid.aemeasurable hY.aemeasurable
  have hg : @Measurable (Ω × B) ℝ≥0∞ (G.prod inferInstance) _ (f ∘ Prod.snd) :=
    hf.comp (@measurable_snd Ω B G _)
  have hc := @Measure.setLIntegral_compProd Ω B G _ (@Measure.map Ω Ω mΩ G id μ) κ _ _ _ hg s hs Set.univ MeasurableSet.univ
  change @Measure.compProd Ω B G _ (@Measure.map Ω Ω mΩ G id μ) κ =
    @Measure.map Ω (Ω × B) mΩ (G.prod inferInstance) (fun a ↦ (id a, Y a)) μ at h
  rw [h] at hc
  rw [@setLIntegral_map Ω (Ω × B) mΩ (G.prod inferInstance) μ _ _ _
    (hs.prod MeasurableSet.univ) hg (hid.prodMk hY)] at hc
  change _ = ∫⁻ a in s, (∫⁻ b in Set.univ, f b ∂κ a)
    ∂(@Measure.map Ω Ω mΩ G id μ) at hc
  simp only [Measure.restrict_univ] at hc
  rw [@setLIntegral_map Ω Ω mΩ G μ _ _ _ hs (hf.lintegral_kernel (κ := κ)) hid] at hc
  have hpre : (fun a ↦ (id a, Y a)) ⁻¹' (s ×ˢ Set.univ) = s := by
    ext a
    simp
  rw [hpre] at hc
  simpa only [Function.comp_def, Set.preimage_id, id_eq] using hc.symm

/-- Conditional Minkowski for two nonnegative variables, including infinite conditional moments. -/
theorem foCondNorm_add_le [IsFiniteMeasure μ] (hG : G ≤ mΩ)
    {q : ℝ} (hq : 1 ≤ q) {X Y : Ω → ℝ≥0∞} (hX : Measurable[mΩ] X) (hY : Measurable[mΩ] Y) :
    @foCondNorm Ω mΩ G μ q (fun ω ↦ X ω + Y ω) ≤ᵐ[μ]
      fun ω ↦ @foCondNorm Ω mΩ G μ q X ω + @foCondNorm Ω mΩ G μ q Y ω := by
  let Z : Ω → ℝ≥0∞ × ℝ≥0∞ := fun ω ↦ (X ω, Y ω)
  have hZ : @Measurable Ω _ mΩ _ Z := hX.prodMk hY
  have hadd : Measurable (fun z : ℝ≥0∞ × ℝ≥0∞ ↦ z.1 + z.2) :=
    measurable_fst.add measurable_snd
  have ht := condLExp_comp_condDistrib (mΩ := mΩ) (μ := μ) hG hZ (hadd.pow_const q)
  have hx := condLExp_comp_condDistrib (mΩ := mΩ) (μ := μ) hG hZ (measurable_fst.pow_const q)
  have hy := condLExp_comp_condDistrib (mΩ := mΩ) (μ := μ) hG hZ (measurable_snd.pow_const q)
  filter_upwards [ht, hx, hy] with ω ht hx hy
  simp only [foCondNorm]
  change μ⁻[(fun z : ℝ≥0∞ × ℝ≥0∞ ↦ (z.1 + z.2) ^ q) ∘ Z | G] ω ^ (1 / q) ≤
    μ⁻[(fun z : ℝ≥0∞ × ℝ≥0∞ ↦ z.1 ^ q) ∘ Z | G] ω ^ (1 / q) +
    μ⁻[(fun z : ℝ≥0∞ × ℝ≥0∞ ↦ z.2 ^ q) ∘ Z | G] ω ^ (1 / q)
  rw [ht, hx, hy, ← eLpNorm_power_mean hadd.aemeasurable (zero_lt_one.trans_le hq), ← eLpNorm_power_mean measurable_fst.aemeasurable
    (zero_lt_one.trans_le hq), ← eLpNorm_power_mean measurable_snd.aemeasurable
    (zero_lt_one.trans_le hq)]
  rw [show (fun z : ℝ≥0∞ × ℝ≥0∞ ↦ z.1 + z.2) = Prod.fst + Prod.snd from
    funext fun _ ↦ rfl]
  exact eLpNorm_add_le (ENNReal.one_le_ofReal.2 hq)

end AnomalousScaling.FirstOrder
