module

public import MatrixChaos.Lengths.GramSde.StildeLaw.Sums
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # The partition sums have the law of the Brownian increment and are independent of the past

Consequences of `gram_sum_integral` with `H = 1` and with `H` the indicator of an event of `𝓕_{τ_0}`.
-/

public section
open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal BoundedContinuousFunction

namespace MatrixChaos
variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {S O : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 : ℝ}

private theorem gram_ext_pi {μ ν : Measure (Fin d → Fin d → ℝ)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ∀ f : (Fin d → Fin d → ℝ) →ᵇ ℝ, ∫ x, f x ∂μ = ∫ x, f x ∂ν) :
    μ = ν :=
  ext_of_forall_integral_eq_of_IsFiniteMeasure h

/-- Finite measures on matrices are determined by their integrals of bounded continuous functions. -/
theorem gram_ext_matrix {μ ν : Measure (Matrix (Fin d) (Fin d) ℝ)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ∀ f : Matrix (Fin d) (Fin d) ℝ →ᵇ ℝ, ∫ x, f x ∂μ = ∫ x, f x ∂ν) :
    μ = ν := by
  have : IsFiniteMeasure (show Measure (Fin d → Fin d → ℝ) from μ) := ‹_›
  have : IsFiniteMeasure (show Measure (Fin d → Fin d → ℝ) from ν) := ‹_›
  exact gram_ext_pi h

variable (hd : 2 ≤ d) (hS : IsSlBrownian P S σS2 0) (hSa : ∀ t, Measurable[𝓕 t] (S t))
  (hind : ∀ s t : ℝ≥0, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => S t ω - S s ω) inferInstance) (𝓕 s) P)
  (hOrth : ∀ t ω, (O t ω)ᵀ * O t ω = 1) (hOa : ∀ t, Measurable[𝓕 t] (O t))

include hd hS hSa hind hOrth hOa in
/-- The partition sums have the law of the increment `S_{τ_k} - S_{τ_0}`. -/
theorem gram_sum_identDistrib {τ : ℕ → ℝ≥0} (hτ : Monotone τ) (k : ℕ) :
    IdentDistrib (gramSum S O τ k) (fun ω => S (τ k) ω - S (τ 0) ω) P P := by
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hA : Measurable (gramSum S O τ k) :=
    (gram_measurable_gramSum hSa hOa hτ k).mono (𝓕.le _) le_rfl
  have hX : Measurable fun ω => S (τ k) ω - S (τ 0) ω := (hS.measurable _).sub (hS.measurable _)
  refine ⟨hA.aemeasurable, hX.aemeasurable, gram_ext_matrix fun f => ?_⟩
  rw [integral_map hA.aemeasurable f.continuous.measurable.aestronglyMeasurable,
    integral_map hX.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  have h := gram_sum_integral hd hS hSa hind hOrth hOa hτ (H := fun _ => 1) measurable_const
    (C := 1) (fun _ => by simp) k f
  simpa using h

include hd hS hSa hind hOrth hOa in
/-- The partition sums are independent of `𝓕_{τ_0}`. -/
theorem gram_sum_indep {τ : ℕ → ℝ≥0} (hτ : Monotone τ) (k : ℕ) :
    Indep (MeasurableSpace.comap (gramSum S O τ k) inferInstance) (𝓕 (τ 0)) P := by
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hA : Measurable (gramSum S O τ k) :=
    (gram_measurable_gramSum hSa hOa hτ k).mono (𝓕.le _) le_rfl
  have hid := gram_sum_identDistrib hd hS hSa hind hOrth hOa hτ k
  rw [Indep_iff]
  rintro _ B ⟨C, hC, rfl⟩ hB
  have hmeas : MeasurableSet B := 𝓕.le _ B hB
  have key : (P.restrict B).map (gramSum S O τ k) = P B • P.map (gramSum S O τ k) := by
    have : IsFiniteMeasure (P B • P.map (gramSum S O τ k)) := Measure.smul_finite _ (measure_ne_top P B)
    refine gram_ext_matrix fun f => ?_
    rw [integral_map hA.aemeasurable f.continuous.measurable.aestronglyMeasurable,
      integral_smul_measure, integral_map hA.aemeasurable f.continuous.measurable.aestronglyMeasurable,
      ← integral_indicator hmeas]
    have h := gram_sum_integral hd hS hSa hind hOrth hOa hτ (H := B.indicator fun _ => 1)
      (measurable_const.indicator hB) (C := 1) (fun ω => by by_cases hω : ω ∈ B <;> simp [hω]) k f
    have e : (fun ω => B.indicator (fun ω => f (gramSum S O τ k ω)) ω) =
        fun ω => B.indicator (fun _ => (1 : ℝ)) ω * f (gramSum S O τ k ω) := funext fun ω => by
      by_cases hω : ω ∈ B <;> simp [hω]
    have hi : ∫ ω, f (gramSum S O τ k ω) ∂P = ∫ ω, f (S (τ k) ω - S (τ 0) ω) ∂P :=
      (hid.comp f.continuous.measurable).integral_eq
    rw [e, h, hi]
    simp [integral_indicator hmeas, Measure.real, smul_eq_mul]
  have := congrArg (fun μ => μ C) key
  simp only [Measure.map_apply hA hC, Measure.restrict_apply (hA hC), Measure.smul_apply,
    smul_eq_mul] at this
  rw [this, mul_comm]

end MatrixChaos
