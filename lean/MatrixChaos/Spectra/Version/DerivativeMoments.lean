module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.SatisfiesK2
import MatrixChaos.Frozen.exists_smooth_version_sepChaos

/-! # Transfer of fixed-time spatial derivative moments -/

public section

open MeasureTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀} {β : ℝ}
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The forward and inverse derivative moments of Proposition 4.3(i) hold for every smooth
continuous version. At each fixed time the two smooth versions agree as spatial functions
almost surely. -/
theorem IsSmoothContVersion.derivative_moment_bounds
    (hE : IsSmoothContVersion hX β E)
    (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) :
    ∀ (k : ℕ) (q : ℝ), 1 ≤ q → ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ≤ T, ∀ x i j,
      Integrable (fun ω => ‖iteratedFDeriv ℝ k (fun y => E t ω y i j) x‖ ^ q) P ∧
      Integrable (fun ω => ‖iteratedFDeriv ℝ k (fun y => (E t ω y)⁻¹ i j) x‖ ^ q) P ∧
      ∫ ω, ‖iteratedFDeriv ℝ k (fun y => E t ω y i j) x‖ ^ q ∂P +
        ∫ ω, ‖iteratedFDeriv ℝ k (fun y => (E t ω y)⁻¹ i j) x‖ ^ q ∂P ≤ C := by
  obtain ⟨F, hF, hsF, _, hM⟩ := exists_smooth_version_sepChaos hd hS hΩ hne hk₀ hX β
  obtain ⟨S, hSct, hSd⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin d))
  let : Countable S := hSct.to_subtype
  have he (t : ℝ≥0) : (E t) =ᵐ[P] F t := by
    have hpt (x : S) : (fun ω => E t ω x) =ᵐ[P] fun ω => F t ω x :=
      (hE.1.2.2.2 t x).trans (hF.2 t x).symm
    filter_upwards [ae_all_iff.2 hpt] with ω hω
    exact funext fun x => (Set.EqOn.closure (fun y hy => hω ⟨y, hy⟩)
      (continuous_matrix fun i j => (hE.2.1 t ω i j).continuous)
      (continuous_matrix fun i j => (hsF t ω i j).continuous)) (hSd x)
  intro k q hq T
  obtain ⟨C, hC⟩ := hM k q hq T
  refine ⟨C, fun t ht x i j => ?_⟩
  have hforward : (fun ω => ‖iteratedFDeriv ℝ k (fun y => E t ω y i j) x‖ ^ q) =ᵐ[P]
      fun ω => ‖iteratedFDeriv ℝ k (fun y => F t ω y i j) x‖ ^ q :=
    (he t).mono fun _ h => congrArg (fun (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) =>
      ‖iteratedFDeriv ℝ k (fun y => g y i j) x‖ ^ q) h
  have hinverse : (fun ω => ‖iteratedFDeriv ℝ k (fun y => (E t ω y)⁻¹ i j) x‖ ^ q) =ᵐ[P]
      fun ω => ‖iteratedFDeriv ℝ k (fun y => (F t ω y)⁻¹ i j) x‖ ^ q :=
    (he t).mono fun _ h => congrArg (fun (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) =>
      ‖iteratedFDeriv ℝ k (fun y => (g y)⁻¹ i j) x‖ ^ q) h
  obtain ⟨h₁, h₂, hb⟩ := hC t ht x i j
  refine ⟨h₁.congr hforward.symm, h₂.congr hinverse.symm, ?_⟩
  rw [integral_congr_ae hforward, integral_congr_ae hinverse]
  exact hb

end MatrixChaos
