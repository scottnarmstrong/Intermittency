module

public import MatrixChaos.Frozen.Defs.TendstoInL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
import MatrixChaos.Common.Law.Convergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! # `L²` limits of adapted random matrices are a.e. equal to adapted ones -/

public section
open MeasureTheory Filter Topology

namespace MatrixChaos
variable {d : ℕ}

private theorem gram_limit_measurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} (hg : ∀ n, Measurable (g n))
    (h : ∀ᵐ x ∂μ, ∃ l, Tendsto (fun n => g n x) atTop (𝓝 l)) :
    ∃ F : Ω → Matrix (Fin d) (Fin d) ℝ, Measurable F ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (F x)) := by
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have : BorelSpace (Matrix (Fin d) (Fin d) ℝ) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  exact measurable_limit_of_tendsto_metrizable_ae (fun n => (hg n).aemeasurable) h

private theorem gram_measurableSet_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {g : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} (hg : ∀ n, Measurable (g n)) :
    MeasurableSet {ω | ∃ l, Tendsto (fun n => g n ω) atTop (𝓝 l)} := by
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have : BorelSpace (Matrix (Fin d) (Fin d) ℝ) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Fin d → Fin d → ℝ))
  exact measurableSet_exists_tendsto hg

/-- An `L²` limit of random matrices measurable for `𝒢` is a.e. equal to a `𝒢`-measurable one. -/
theorem gram_ae_eq_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ)
    {A : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} {L : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ n, Measurable[𝒢] (A n)) (h : TendstoInL2 P A atTop L) :
    ∃ F : Ω → Matrix (Fin d) (Fin d) ℝ, Measurable[𝒢] F ∧ L =ᵐ[P] F := by
  obtain ⟨φ, hφ, hae⟩ := h.exists_seq_ae_tendsto
  have : T2Space (Matrix (Fin d) (Fin d) ℝ) := inferInstanceAs (T2Space (Fin d → Fin d → ℝ))
  have hset := @gram_measurableSet_tendsto d Ω 𝒢 (fun n => A (φ n)) (fun n => hA (φ n))
  have hnull : P {ω | ∃ l, Tendsto (fun n => A (φ n) ω) atTop (𝓝 l)}ᶜ = 0 :=
    measure_mono_null (fun ω hω hω' => hω ⟨L ω, hω'⟩) (ae_iff.1 hae)
  have htrim : ∀ᵐ x ∂P.trim h𝒢, ∃ l, Tendsto (fun n => A (φ n) x) atTop (𝓝 l) := by
    rw [ae_iff]
    change P.trim h𝒢 {ω | ∃ l, Tendsto (fun n => A (φ n) ω) atTop (𝓝 l)}ᶜ = 0
    rw [trim_measurableSet_eq h𝒢 (@MeasurableSet.compl _ _ 𝒢 hset)]
    exact hnull
  obtain ⟨F, hF, hF'⟩ := @gram_limit_measurable d Ω 𝒢 _ (fun n => A (φ n)) (fun n => hA (φ n)) htrim
  refine ⟨F, hF, ?_⟩
  filter_upwards [ae_of_ae_trim h𝒢 hF', hae] with ω h1 h2
  exact tendsto_nhds_unique h2 h1

end MatrixChaos
