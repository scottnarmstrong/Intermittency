module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration

/-!
# Conditioning on a larger σ-algebra which is independent of the new information

AZ Lemma `l.loc.meas` (`sections/12-local-stability.tex:62`): if `𝒜 ≤ ℬ`, `𝒞` is independent of
`ℬ` and `f` is `𝒜 ∨ 𝒞`-measurable, then `E[f | ℬ] = E[f | 𝒜]`. The source writes `f = Φ(G, S)`
and integrates against the law of `S`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace AnomalousScaling.LocalStability

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- `E[f | ℬ] = E[f | 𝒜]` for an `𝒜 ∨ 𝒞`-measurable `f`, `𝒜 ≤ ℬ`, `𝒞` independent of `ℬ`. -/
theorem condExp_ae_eq_condExp_of_indep_sup {𝒜 ℬ 𝒞 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (hAB : 𝒜 ≤ ℬ)
    (hB : ℬ ≤ mΩ) (hC : 𝒞 ≤ mΩ) (hind : Indep 𝒞 ℬ μ) {f : Ω → E}
    (hf : StronglyMeasurable[𝒜 ⊔ 𝒞] f) (hfi : Integrable f μ) : μ[f | ℬ] =ᵐ[μ] μ[f | 𝒜] := by
  have hA : 𝒜 ≤ mΩ := hAB.trans hB
  have hAC : 𝒜 ⊔ 𝒞 ≤ mΩ := sup_le hA hC
  refine (ae_eq_condExp_of_forall_setIntegral_eq hB hfi
    (fun s _ _ ↦ integrable_condExp.integrableOn) (fun s hs _ ↦ ?_)
    (stronglyMeasurable_condExp.mono hAB).aestronglyMeasurable).symm
  have hsm : MeasurableSet s := hB s hs
  set χ : Ω → ℝ := s.indicator fun _ ↦ 1 with hχ
  have hχi : Integrable χ μ := (integrable_const 1).indicator hsm
  set h : Ω → ℝ := μ[χ | 𝒜] with hh
  have hhm : StronglyMeasurable[𝒜] h := stronglyMeasurable_condExp
  have hh0 : 0 ≤ᵐ[μ] h := condExp_nonneg
    (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have hh1 : ∀ᵐ ω ∂μ, ‖h ω‖ ≤ 1 := by
    have h1 : h ≤ᵐ[μ] μ[fun _ ↦ (1 : ℝ) | 𝒜] := condExp_mono hχi (integrable_const 1)
      (ae_of_all _ fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω)
    rw [condExp_const hA] at h1
    filter_upwards [h1, hh0] with ω h2 h3
    rw [Real.norm_of_nonneg h3]
    exact h2
  -- the two measures `E ↦ μ(E ∩ s)` and `h dμ` agree on `𝒜 ∨ 𝒞`
  set ν := μ.withDensity fun ω ↦ ENNReal.ofReal (h ω) with hν
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal integrable_condExp.2
  have hνapp (t : Set Ω) (ht : MeasurableSet t) : ν t = ENNReal.ofReal (∫ ω in t, h ω ∂μ) := by
    rw [hν, withDensity_apply _ ht, ofReal_integral_eq_lintegral_ofReal
      integrable_condExp.integrableOn (ae_restrict_of_ae hh0)]
  have hrect (a : Set Ω) (ha : MeasurableSet[𝒜] a) (c : Set Ω) (hc : MeasurableSet[𝒞] c) :
      (μ.restrict s) (a ∩ c) = ν (a ∩ c) := by
    have ham : MeasurableSet a := hA a ha
    have hcm : MeasurableSet c := hC c hc
    have hind' := (Indep_iff _ _ _).1 hind
    have hprod : ∫ ω in a ∩ c, h ω ∂μ = μ.real c * ∫ ω in a, h ω ∂μ := by
      have hfun : IndepFun (c.indicator fun _ ↦ (1 : ℝ)) (a.indicator h) μ := by
        rw [IndepFun_iff_Indep]
        refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hind ?_) ?_
        · exact ((hhm.indicator ha).mono hAB).measurable.comap_le
        · exact (measurable_const.indicator hc).comap_le
      have h1 := hfun.integral_fun_mul_eq_mul_integral
        (aestronglyMeasurable_const.indicator hcm) (integrable_condExp.indicator ham).1
      rw [integral_indicator_const _ hcm, integral_indicator ham, smul_eq_mul, mul_one] at h1
      rw [← h1, ← integral_indicator (ham.inter hcm)]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      by_cases h1 : ω ∈ a <;> by_cases h2 : ω ∈ c <;> simp [h1, h2]
    have hmeas : ∫ ω in a, h ω ∂μ = μ.real (a ∩ s) := by
      rw [hh, setIntegral_condExp hA hχi ha, hχ, setIntegral_indicator hsm,
        setIntegral_const, smul_eq_mul, mul_one]
    rw [Measure.restrict_apply (ham.inter hcm), hνapp _ (ham.inter hcm), hprod, hmeas,
      ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, ofReal_measureReal,
      Set.inter_right_comm, Set.inter_comm, hind' c (a ∩ s) hc
        (@MeasurableSet.inter _ ℬ _ _ (hAB a ha) hs)]
  have htrim : (μ.restrict s).trim hAC = ν.trim hAC := by
    refine ext_of_generate_finite
      (Set.image2 (· ∩ ·) {a | MeasurableSet[𝒜] a} {c | MeasurableSet[𝒞] c}) ?_ ?_ ?_ ?_
    · refine le_antisymm (sup_le (fun a ha ↦ ?_) (fun c hc ↦ ?_))
        (MeasurableSpace.generateFrom_le ?_)
      · exact MeasurableSpace.measurableSet_generateFrom
          ⟨a, ha, Set.univ, @MeasurableSet.univ _ 𝒞, Set.inter_univ a⟩
      · exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, @MeasurableSet.univ _ 𝒜, c, hc, Set.univ_inter c⟩
      · rintro _ ⟨a, ha, c, hc, rfl⟩
        exact @MeasurableSet.inter _ (𝒜 ⊔ 𝒞) _ _ ((le_sup_left : 𝒜 ≤ 𝒜 ⊔ 𝒞) a ha)
          ((le_sup_right : 𝒞 ≤ 𝒜 ⊔ 𝒞) c hc)
    · rintro _ ⟨a, ha, c, hc, rfl⟩ _ ⟨a', ha', c', hc', rfl⟩ _
      exact ⟨a ∩ a', @MeasurableSet.inter _ 𝒜 _ _ ha ha', c ∩ c',
        @MeasurableSet.inter _ 𝒞 _ _ hc hc', Set.inter_inter_inter_comm _ _ _ _⟩
    · rintro _ ⟨a, ha, c, hc, rfl⟩
      have hac : MeasurableSet[𝒜 ⊔ 𝒞] (a ∩ c) := @MeasurableSet.inter _ (𝒜 ⊔ 𝒞) _ _
        ((le_sup_left : 𝒜 ≤ 𝒜 ⊔ 𝒞) a ha) ((le_sup_right : 𝒞 ≤ 𝒜 ⊔ 𝒞) c hc)
      rw [trim_measurableSet_eq hAC hac, trim_measurableSet_eq hAC hac]
      exact hrect a ha c hc
    · rw [trim_measurableSet_eq hAC (@MeasurableSet.univ _ (𝒜 ⊔ 𝒞)),
        trim_measurableSet_eq hAC (@MeasurableSet.univ _ (𝒜 ⊔ 𝒞))]
      have h := hrect Set.univ (@MeasurableSet.univ _ 𝒜) Set.univ (@MeasurableSet.univ _ 𝒞)
      rwa [Set.univ_inter] at h
  have hleft : ∫ ω in s, f ω ∂μ = ∫ ω, h ω • f ω ∂μ := by
    rw [integral_trim hAC hf, htrim, ← integral_trim hAC hf, hν,
      integral_withDensity_eq_integral_toReal_smul₀
        (integrable_condExp.1.aemeasurable.ennreal_ofReal)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hh0] with ω hω
    rw [ENNReal.toReal_ofReal hω]
  have hpull : μ[h • f | 𝒜] =ᵐ[μ] h • μ[f | 𝒜] :=
    condExp_smul_of_aestronglyMeasurable_left hhm.aestronglyMeasurable
      (hfi.bdd_smul 1 integrable_condExp.1 hh1) hfi
  have hχg : χ • μ[f | 𝒜] = s.indicator (μ[f | 𝒜]) := by
    funext ω
    by_cases hω : ω ∈ s <;> simp [hχ, hω]
  have hpull' : μ[χ • μ[f | 𝒜] | 𝒜] =ᵐ[μ] h • μ[f | 𝒜] :=
    condExp_smul_of_aestronglyMeasurable_right hχi
      (hχg ▸ integrable_condExp.indicator hsm) stronglyMeasurable_condExp.aestronglyMeasurable
  calc ∫ ω in s, (μ[f | 𝒜]) ω ∂μ = ∫ ω, (χ • μ[f | 𝒜]) ω ∂μ := by
        rw [hχg, integral_indicator hsm]
    _ = ∫ ω, (h • μ[f | 𝒜]) ω ∂μ := by
        rw [← integral_condExp hA]
        exact integral_congr_ae hpull'
    _ = ∫ ω, (h • f) ω ∂μ := by
        rw [← integral_condExp hA (f := h • f)]
        exact integral_congr_ae hpull.symm
    _ = ∫ ω in s, f ω ∂μ := hleft.symm

end AnomalousScaling.LocalStability
