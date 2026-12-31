module

public import MatrixChaos.Spectra.Tilt.RandomMeasure
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
import Mathlib.Topology.UrysohnsLemma

/-! Identification of a random measure's mean from nonnegative test integrals. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal CompactlySupported

namespace MatrixChaos.Spectra

variable {V Ω : Type*} [MetricSpace V] [ProperSpace V] [SecondCountableTopology V]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Ω]

/-- If the mean measure agrees on every nonnegative continuous compactly supported test with
a locally finite deterministic measure, then the two measures agree. -/
theorem bind_eq_of_tilt_test_means {P : Measure Ω} {σ : Ω → Measure V}
    (hσ : AEMeasurable σ P) {ν : Measure V} [IsLocallyFiniteMeasure ν]
    (hT : ∀ f : C_c(V, ℝ), 0 ≤ f →
      (∫⁻ ω, ∫⁻ x, ENNReal.ofReal (f x) ∂σ ω ∂P) = ∫⁻ x, ENNReal.ofReal (f x) ∂ν) :
    P.bind σ = ν := by
  let μ := P.bind σ
  have heq (f : C_c(V, ℝ)) (hf : 0 ≤ f) :
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ∫⁻ x, ENNReal.ofReal (f x) ∂ν :=
    (Measure.lintegral_bind hσ (ENNReal.measurable_ofReal.comp f.continuous.measurable).aemeasurable).trans
      (hT f hf)
  have hc (K : Set V) (hK : IsCompact K) : μ K < ⊤ := by
    obtain ⟨g, h1, hcomp, _, hg⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (Set.subset_univ K)
    let f : C_c(V, ℝ) := ⟨g, hcomp⟩
    have hfn : 0 ≤ f := fun x => (hg x).1
    have hle (x : V) : K.indicator 1 x ≤ ENNReal.ofReal (f x) := by
      change K.indicator 1 x ≤ ENNReal.ofReal (g x)
      by_cases hx : x ∈ K
      · simp [hx, h1 hx]
      · simp [hx]
    calc
      μ K = ∫⁻ x, K.indicator 1 x ∂μ := (lintegral_indicator_one hK.measurableSet).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := lintegral_mono hle
      _ = ∫⁻ x, ENNReal.ofReal (f x) ∂ν := heq f hfn
      _ < ⊤ := by
        rw [← ofReal_integral_eq_lintegral_ofReal f.integrable (.of_forall hfn)]
        exact ENNReal.ofReal_lt_top
  let : IsLocallyFiniteMeasure μ := ⟨fun x => by
    obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
    exact ⟨K, hx, hc K hK⟩⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
  intro f
  have hf : 0 ≤ f.toReal := CompactlySupportedContinuousMap.toReal_nonneg
  have he := heq f.toReal hf
  rw [← ofReal_integral_eq_lintegral_ofReal f.toReal.integrable (.of_forall hf),
    ← ofReal_integral_eq_lintegral_ofReal f.toReal.integrable (.of_forall hf)] at he
  simpa only [CompactlySupportedContinuousMap.toReal_apply, μ] using
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf) (integral_nonneg hf)).mp he

end MatrixChaos.Spectra
