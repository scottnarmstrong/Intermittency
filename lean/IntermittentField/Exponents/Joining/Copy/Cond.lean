module

public import IntermittentField.Exponents.Joining.Copy.Kernel
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import AnomalousScaling.Weighted.TreeBottom.CondHolder

/-!
# The conditional bound for the copy (08:223)

If `E[S | 𝒢] ≤ κ` on `G ∈ 𝒢` and `ω'` is the conditional copy of `ω` given `m ≤ 𝒢`, then
`E[1_G(ω) S(ω) H(ω')] ≤ E[1_G(ω) κ(ω) H(ω')]`, for the completed law `Pc` of `P` (a σ-algebra `m₁ ≥ mΩ` whose
measurable sets are the sets equal almost everywhere to a measurable set).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IntermittentField

variable {Ω : Type*} {m₁ 𝒢 m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]

/-- `E[1_G(ω) S(ω) H(ω')] ≤ E[1_G(ω) κ(ω) H(ω')]` for the conditional copy `ω'` of `ω` given `m ≤ 𝒢`, if
`E[S | 𝒢] ≤ κ` on `G ∈ 𝒢`, with `κ` almost everywhere equal to a measurable function. The completed law `Pc` (a
measure on `m₁ ≥ mΩ` with `Pc s = P s` for all `s`, whose measurable sets are equal almost everywhere to measurable
sets) carries the conditional expectation. -/
theorem excopy_cond_le_var (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ) (hm𝒢 : m ≤ 𝒢)
    (h𝒢 : 𝒢 ≤ m₁) (h1 : mΩ ≤ m₁) (Pc : @Measure Ω m₁) (hPc : ∀ s, Pc s = P s)
    (hnull : ∀ s, MeasurableSet[m₁] s → ∃ t, MeasurableSet t ∧ s =ᵐ[Pc] t)
    {G : Set Ω} (hG : MeasurableSet[𝒢] G) {κ S H : Ω → ℝ≥0∞} (hκ : AEMeasurable κ P)
    (hS : Measurable S) (hH : Measurable H)
    (hc : ∀ᵐ ω ∂Pc, ω ∈ G → Pc⁻[S | 𝒢] ω ≤ κ ω) :
    ∫⁻ q, G.indicator S q.1 * H q.2 ∂excopyLaw P hm ≤ ∫⁻ q, G.indicator κ q.1 * H q.2 ∂excopyLaw P hm := by
  classical
  have : IsProbabilityMeasure Pc := ⟨by rw [hPc]; exact measure_univ⟩
  have htrim : Pc.trim h1 = P := Measure.ext fun s hs ↦ by rw [trim_measurableSet_eq h1 hs, hPc]
  have hae : ∀ p : Ω → Prop, (∀ᵐ ω ∂Pc, p ω) ↔ ∀ᵐ ω ∂P, p ω := fun p ↦ by simp only [ae_iff, hPc]
  obtain ⟨G', hG', hGG'⟩ := hnull G (h𝒢 _ hG)
  have hGP : ∀ᵐ ω ∂P, ω ∈ G ↔ ω ∈ G' := (hae _).1 (hGG'.mono fun ω h ↦ by simp [h])
  have hGc : ∀ᵐ ω ∂Pc, ω ∈ G ↔ ω ∈ G' := (hae _).2 hGP
  have hκc : ∀ᵐ ω ∂Pc, κ ω = hκ.mk κ ω := (hae _).2 hκ.ae_eq_mk
  set K : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ y, H y ∂condExpKernel P m ω with hK
  have hKm : Measurable[m] K := hH.lintegral_kernel
  have hKπ : Measurable K := hKm.mono hm le_rfl
  have hq : ∀ᵐ q ∂excopyLaw P hm, (q.1 ∈ G ↔ q.1 ∈ G') ∧ κ q.1 = hκ.mk κ q.1 := by
    have hqm := (measurable_fst (α := Ω) (β := Ω)).quasiMeasurePreserving (excopyLaw P hm)
    rw [excopy_map_fst P hm] at hqm
    exact (hqm.ae hGP).and (hqm.ae hκ.ae_eq_mk)
  have e1 : ∀ T : Ω → ℝ≥0∞, Measurable T → (∀ᵐ q ∂excopyLaw P hm, G.indicator T q.1 = G'.indicator T q.1) ∧
      ∫⁻ q, G'.indicator T q.1 * H q.2 ∂excopyLaw P hm = ∫⁻ ω, G'.indicator T ω * K ω ∂P :=
    fun T hT ↦ ⟨hq.mono fun q h ↦ by simp only [Set.indicator, h.1],
      (excopy_lintegral_prod P hm (hT.indicator hG') hH)⟩
  have e2 : ∀ T : Ω → ℝ≥0∞, Measurable T → ∫⁻ ω, G'.indicator T ω * K ω ∂P = ∫⁻ ω, G'.indicator T ω * K ω ∂Pc :=
    fun T hT ↦ by
      rw [← htrim]
      exact lintegral_trim h1 ((hT.indicator hG').mul hKπ)
  set g : Ω → ℝ≥0∞ := G.indicator K with hg
  have hg𝒢 : Measurable[𝒢] g := (hKm.mono hm𝒢 le_rfl).indicator hG
  have hSm : AEMeasurable S Pc := (hS.mono h1 le_rfl).aemeasurable
  have hlhs : ∫⁻ q, G.indicator S q.1 * H q.2 ∂excopyLaw P hm = ∫⁻ ω, G'.indicator S ω * K ω ∂Pc := by
    rw [← e2 S hS, ← (e1 S hS).2]
    exact lintegral_congr_ae (((e1 S hS).1).mono fun q h ↦ by simp only [h])
  have hrhs : ∫⁻ q, G.indicator κ q.1 * H q.2 ∂excopyLaw P hm = ∫⁻ ω, G'.indicator (hκ.mk κ) ω * K ω ∂Pc := by
    rw [← e2 _ hκ.measurable_mk, ← (e1 _ hκ.measurable_mk).2]
    refine lintegral_congr_ae (hq.mono fun q h ↦ ?_)
    simp only [Set.indicator, h.1, h.2]
  rw [hlhs, hrhs]
  calc ∫⁻ ω, G'.indicator S ω * K ω ∂Pc = ∫⁻ ω, g ω * S ω ∂Pc := by
        refine lintegral_congr_ae (hGc.mono fun ω h ↦ ?_)
        by_cases hω : ω ∈ G
        · simp [hg, Set.indicator, hω, h.1 hω, mul_comm]
        · simp [hg, Set.indicator, hω, mt h.2 hω]
    _ = ∫⁻ ω, Pc⁻[fun ω ↦ g ω * S ω | 𝒢] ω ∂Pc := (lintegral_condLExp h𝒢 Pc _).symm
    _ = ∫⁻ ω, g ω * Pc⁻[S | 𝒢] ω ∂Pc :=
        lintegral_congr_ae (AnomalousScaling.Weighted.wtCondLExp_mul_of_measurable h𝒢 hg𝒢 hSm)
    _ ≤ ∫⁻ ω, G'.indicator (hκ.mk κ) ω * K ω ∂Pc := by
        refine lintegral_mono_ae ((hc.and (hGc.and hκc)).mono fun ω h ↦ ?_)
        by_cases hω : ω ∈ G
        · simp only [hg, Set.indicator, hω, h.2.1.1 hω, ite_true, ← h.2.2]
          rw [mul_comm]
          exact mul_le_mul' (h.1 hω) le_rfl
        · simp [hg, hω, mt h.2.1.2 hω]

end IntermittentField
