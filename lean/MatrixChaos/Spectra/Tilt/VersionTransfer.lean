module

public import MatrixChaos.Spectra.Flow
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import MatrixChaos.Energy.Vague.Tests
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Two reductions for tilt limits: one smooth version suffices, and countably many continuous
tests determine a locally finite measure. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology TopologicalSpace
open scoped ENNReal NNReal CompactlySupported

namespace MatrixChaos.Spectra

/-- A fixed countable family of compactly supported continuous tests separates the locally finite
measures. -/
theorem exists_measure_separating_tests {V : Type*} [MetricSpace V] [ProperSpace V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V] (o : V) :
    ∃ g : ℕ ⊕ ℕ × ℕ → C_c(V, ℝ), ∀ μ ν : Measure V, IsLocallyFiniteMeasure μ →
      IsLocallyFiniteMeasure ν → (∀ n, ∫ x, g n x ∂μ = ∫ x, g n x ∂ν) → μ = ν := by
  obtain ⟨g, _, htests⟩ := Energy.exists_vague_convergence_tests o
  refine ⟨g, fun μ ν hμ hν hg => ?_⟩
  -- The two integral maps, on the filter containing both of them.
  let S (i : Bool) : C_c(V, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x, f x ∂(if i then μ else ν)
      map_add' := fun f g => by
        cases i
        · exact integral_add (μ := ν) f.integrable g.integrable
        · exact integral_add (μ := μ) f.integrable g.integrable
      map_smul' := fun c f => integral_const_mul c f }
  choose L hL using htests (⊤ : Filter Bool) S (fun i f hf => integral_nonneg hf)
    (fun n => ⟨S true (g n), tendsto_const_nhds.congr fun i => by
      cases i
      · exact hg n
      · rfl⟩)
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  have H (i : Bool) : S i f = L f := tendsto_nhds_unique tendsto_const_nhds
    ((hL f).comp (tendsto_top : Tendsto (fun _ : Unit => i) (pure ()) ⊤))
  exact (H true).trans (H false).symm

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {hd : 2 ≤ d} {hv0 : 0 < energyExponent d σS2 β}
  {θ : Fin d → ℝ} {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- A random measure which is the vague limit of the tilt for one smooth version is a tilt
limit. -/
theorem isTiltLimit_of_version (hE' : IsSmoothContVersion hX β E') (hθ : θ ∈ sumZero d)
    (hΞm : Measurable Ξ) (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hv : energyExponent d σS2 β < 2 * d)
    (hI : qrRate d hd (energyExponent d σS2 β) hv0
      (tiltPoint d hd (energyExponent d σS2 β) θ hθ) < d)
    {σ : Ω → Measure (EuclideanSpace ℝ (Fin d))} (hσm : AEMeasurable σ P)
    (hσf : ∀ ω, IsLocallyFiniteMeasure (σ ω))
    (hi : ∀ j : ℕ, ∀ᵐ ω ∂P, LocallyIntegrable (fun x =>
      tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ j ω x
        (detOneFlow_mul_frame_det_ne_zero hE' hΞ j ω x)) volume)
    (hlim : ∀ᵐ ω ∂P, ∀ f : C_c(EuclideanSpace ℝ (Fin d), ℝ), Tendsto (fun j : ℕ =>
      ∫ x, f x * tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ j ω x
        (detOneFlow_mul_frame_det_ne_zero hE' hΞ j ω x)) atTop (𝓝 (∫ x, f x ∂σ ω))) :
    IsTiltLimit hX β hd hv0 θ Ξ σ := by
  refine ⟨hθ, hΞm, hΞ, hv, hI, ⟨E', hE'⟩, hσm, hσf, fun E₁ hE₁ => ?_⟩
  have he (j : ℕ) : ∀ᵐ ω ∂P, ∀ x, E₁ j ω x = E' j ω x := by
    have h (n : ℕ) := (hE₁.1.2.2.2 j (denseSeq _ n)).trans (hE'.1.2.2.2 j (denseSeq _ n)).symm
    filter_upwards [ae_all_iff.2 h] with ω hω x
    ext i k
    exact (denseRange_denseSeq _).induction_on (p := fun y => E₁ j ω y i k = E' j ω y i k) x
      (isClosed_eq (hE₁.2.1 j ω i k).continuous (hE'.2.1 j ω i k).continuous)
      (fun n => congrArg (fun M => M i k) (hω n))
  have hw (j : ℕ) : ∀ᵐ ω ∂P, (fun x => tiltWeight σS2 σΩ2 β E₁ hd hv0 θ hθ Ξ hΞm hΞ j ω x
      (detOneFlow_mul_frame_det_ne_zero hE₁ hΞ j ω x)) = fun x =>
      tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ j ω x
        (detOneFlow_mul_frame_det_ne_zero hE' hΞ j ω x) := by
    filter_upwards [he j] with ω hω
    funext x
    simp only [tiltWeight, dotProduct, Pi.sub_apply, qrLog, detOneFlow, hω x]
  refine ⟨fun j => (hi j).mp ((hw j).mono fun ω hω h => ?_), ?_⟩
  · change LocallyIntegrable (fun x => _) volume
    rw [hω]
    exact h
  · filter_upwards [hlim, ae_all_iff.2 hw] with ω hσ' hw' f hfc hfs
    exact (hσ' ⟨⟨f, hfc⟩, hfs⟩).congr fun j =>
      integral_congr_ae (.of_forall fun x => congrArg (f x * ·) (congrFun (hw' j) x).symm)

end MatrixChaos.Spectra
