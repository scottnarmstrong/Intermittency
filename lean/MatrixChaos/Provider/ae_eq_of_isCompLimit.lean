module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompLimit
import MatrixChaos.Composition.Signed.Unique.Dense
import MatrixChaos.Composition.Signed.Unique.Limits

/-! Proof of `MatrixChaos.ae_eq_of_isCompLimit`: well-definedness of the limit `M^comp` of
Proposition 3.4(ii). For each test `Φ`, `⟨Φ, M⟩` and `⟨Φ, M'⟩` are `L²` limits of the same family
`⟨Φ, E_t⟩`, hence agree almost surely; a countable family of tests determines a distribution
(density in each `𝓓_K`), so the two distributions agree almost surely. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Well-definedness of "the limit `M^comp`" (not a statement of the paper; as
`ae_eq_of_isSepChaosLimit`): two random distributions with the property of Proposition 3.4(ii) agree
almost surely. -/
theorem ae_eq_of_isCompLimit (_hd : 2 ≤ d) (_hQ : IsIsotropicDivFreeCov Q)
    (_hW : IsCompNoise P W Q) {γ : ℝ} (_hγ : 0 < γ) (_hφ : IsCompFlow P W (fun _ => γ) φ)
    {M M' : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤} (hM : IsCompLimit P φ M) (hM' : IsCompLimit P φ M') :
    ∀ᵐ ω ∂P, M ω = M' ω := by
  have _ : IsProbabilityMeasure P := inferInstance
  obtain ⟨B, -, hBc, hB⟩ := exists_countable_tests_determine (d := d) Set.univ
  have hpair (Φ : Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
      ∀ᵐ ω ∂P, matPairing Φ (M ω) = matPairing Φ (M' ω) :=
    ae_eq_of_tendsto_eLpNorm_two (F := fun (t : ℝ≥0) ω => funPairing (testMatrix Φ) (compE φ 0 t ω))
      (hM.2 Φ).2 (hM'.2 Φ).2
  filter_upwards [(ae_ball_iff hBc).2 fun Φ _ => hpair Φ] with ω hω
  have h0 := hB (fun Φ => matPairing Φ (M ω) - matPairing Φ (M' ω))
    ((RandDist.continuous_matPairing _).sub (RandDist.continuous_matPairing _))
    fun Φ hΦ => sub_eq_zero.2 (hω Φ hΦ) 
  ext φ i j
  have := h0 (Pi.single i (Pi.single j φ)) trivial
  rwa [RandDist.matPairing_single, RandDist.matPairing_single, sub_eq_zero] at this

end MatrixChaos.Provider
