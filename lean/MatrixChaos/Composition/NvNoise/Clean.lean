module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import MatrixChaos.Frozen.Defs.IsStationaryField
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.Topology.Sequences

/-!
# Measurable cleaning of a continuous Gaussian field

A field `ψ` whose point evaluations are a.e. measurable and whose sample paths are continuous
agrees, off a measurable null set `N`, with a field whose point evaluations are measurable.

# Properties of the cleaned field

The scalar field `cleanField N ψ i x ω = ψ ω x i` off a null set `N`, and `0` on it, is again a
centred Gaussian field with the covariance of `ψ`.
-/

public section

namespace MatrixChaos.NvNoise

section

open MeasureTheory ProbabilityTheory Filter Topology

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ψ : Ω → EuclideanSpace ℝ (Fin d) → Fin d → ℝ}

theorem exists_measurable_null_clean
    (hg : IsGaussianProcess (fun x ω => ψ ω x) P) (hs : ∀ ω, Continuous (ψ ω)) :
    ∃ N : Set Ω, MeasurableSet N ∧ P N = 0 ∧
      ∀ (i : Fin d) x, Measurable (Nᶜ.indicator fun ω => ψ ω x i) := by
  obtain ⟨D, hD⟩ : ∃ D : ℕ → EuclideanSpace ℝ (Fin d), DenseRange D := by
    obtain ⟨D, hD⟩ := TopologicalSpace.exists_dense_seq (EuclideanSpace ℝ (Fin d))
    exact ⟨D, hD⟩
  have hae (n : ℕ) (i : Fin d) : AEMeasurable (fun ω => ψ ω (D n) i) P :=
    (measurable_pi_apply i).comp_aemeasurable (hg.hasGaussianLaw_eval (D n)).aemeasurable
  have hN : P (⋃ n, ⋃ i, {ω | ψ ω (D n) i ≠ (hae n i).mk _ ω}) = 0 := by
    refine measure_iUnion_null fun n => measure_iUnion_null fun i => ?_
    exact (hae n i).ae_eq_mk
  refine ⟨toMeasurable P (⋃ n, ⋃ i, {ω | ψ ω (D n) i ≠ (hae n i).mk _ ω}),
    measurableSet_toMeasurable _ _, by rwa [measure_toMeasurable], fun i x => ?_⟩
  set N := toMeasurable P (⋃ n, ⋃ i, {ω | ψ ω (D n) i ≠ (hae n i).mk _ ω})
  obtain ⟨z, hzD, hz⟩ := mem_closure_iff_seq_limit.1 (by rw [hD.closure_range]; trivial : x ∈
    closure (Set.range D))
  choose s hs' using hzD
  refine measurable_of_tendsto_metrizable (f := fun k => Nᶜ.indicator ((hae (s k) i).mk _))
    (fun k => ((hae (s k) i).measurable_mk).indicator (measurableSet_toMeasurable _ _).compl)
    (tendsto_pi_nhds.2 fun ω => ?_)
  by_cases hω : ω ∈ N
  · simp [hω]
  · have h1 : ∀ k, (hae (s k) i).mk _ ω = ψ ω (z k) i := fun k => by
      have : ω ∉ {ω | ψ ω (D (s k)) i ≠ (hae (s k) i).mk _ ω} := fun h =>
        hω (subset_toMeasurable _ _ (Set.mem_iUnion₂.2 ⟨s k, i, h⟩))
      simpa [hs' k] using (not_not.1 this).symm
    have hm : ω ∈ Nᶜ := hω
    simp only [Set.indicator_of_mem hm, h1]
    exact ((continuous_apply i).tendsto _ |>.comp ((hs ω).tendsto x |>.comp hz))

end

section

open MeasureTheory ProbabilityTheory

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ψ : Ω → EuclideanSpace ℝ (Fin d) → Fin d → ℝ}

/-- The field `ψ`, set to zero on `N`, in coordinates. -/
@[expose] noncomputable def cleanField (N : Set Ω) (ψ : Ω → EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : Ω → ℝ :=
  Nᶜ.indicator fun ω => ψ ω x i

theorem cleanField_ae {N : Set Ω} (hN : P N = 0) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    cleanField N ψ i x =ᵐ[P] fun ω => ψ ω x i := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with ω h
  exact Set.indicator_of_mem (show ω ∈ Nᶜ from h) _

omit [MeasurableSpace Ω] in
theorem contDiff_cleanField {N : Set Ω} (hs : ∀ ω, ContDiff ℝ (⊤ : ℕ∞) (ψ ω)) (i : Fin d) (ω : Ω) :
    ContDiff ℝ (⊤ : ℕ∞) fun x => cleanField N ψ i x ω := by
  by_cases h : ω ∈ N
  · simpa [cleanField, h] using contDiff_const
  · simpa [cleanField, show ω ∈ Nᶜ from h] using
      (contDiff_pi.1 (hs ω) i)

theorem isGaussianProcess_cleanField {N : Set Ω} (hN : P N = 0)
    (hg : IsGaussianProcess (fun x ω => ψ ω x) P) :
    IsGaussianProcess (fun p : Fin d × EuclideanSpace ℝ (Fin d) => cleanField N ψ p.1 p.2) P := by
  refine IsGaussianProcess.congr (X := fun p : Fin d × EuclideanSpace ℝ (Fin d) => fun ω =>
    ψ ω p.2 p.1) ?_ fun p => (cleanField_ae hN p.1 p.2).symm
  refine hg.of_isGaussianProcess (F := ℝ) fun p => ?_
  let L : (({p.2} : Finset (EuclideanSpace ℝ (Fin d))) → Fin d → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj p.1 : (Fin d → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj (⟨p.2, Finset.mem_singleton_self _⟩ :
        ({p.2} : Finset (EuclideanSpace ℝ (Fin d)))))
  exact ⟨{p.2}, L, fun ω => rfl⟩

theorem integral_cleanField_mul {N : Set Ω} (hN : P N = 0) (i k : Fin d)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, cleanField N ψ i x ω * cleanField N ψ k y ω ∂P = ∫ ω, ψ ω x i * ψ ω y k ∂P :=
  integral_congr_ae <| by
    filter_upwards [cleanField_ae (ψ := ψ) hN i x, cleanField_ae (ψ := ψ) hN k y] with ω h₁ h₂
    rw [h₁, h₂]

theorem integral_stationary_mul (hst : IsStationaryField P ψ) (i k : Fin d)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ψ ω x i * ψ ω y k ∂P = ∫ ω, ψ ω (x - y) i * ψ ω 0 k ∂P := by
  have h1 : Measurable fun f : EuclideanSpace ℝ (Fin d) → Fin d → ℝ => f (x - y) i :=
    (measurable_pi_apply i).comp (measurable_pi_apply (x - y))
  have h2 : Measurable fun f : EuclideanSpace ℝ (Fin d) → Fin d → ℝ => f 0 k :=
    (measurable_pi_apply k).comp (measurable_pi_apply 0)
  have hF : Measurable fun f : EuclideanSpace ℝ (Fin d) → Fin d → ℝ => f (x - y) i * f 0 k :=
    h1.mul h2
  have := ((hst y).comp hF).integral_eq
  simpa [Function.comp_def] using this

end

end MatrixChaos.NvNoise
