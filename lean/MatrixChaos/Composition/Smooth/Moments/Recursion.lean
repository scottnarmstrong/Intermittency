module

public import MatrixChaos.Composition.Moments.Recursion
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-! # The moment recursion for vectors of a finite-dimensional inner product space

`flowMoment_recursion_le` is stated for vectors of `ℝ^d`; this is the same statement for the vectors
of any finite-dimensional real inner product space `H` (here: arrays of the derivatives in all
basis directions), by transport along an isometry `H ≃ ℝ^{dim H}`.
-/

public section

open MeasureTheory ProbabilityTheory Finset Module
open scoped ENNReal

namespace MatrixChaos

/-- **Moment recursion** in a finite-dimensional inner product space `H`:
`flowMoment_recursion_le` with values of `Z` and `Φ` in `H`. -/
theorem flowMoment_recursion_le_of_isometry {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {q : ℕ} (hq : 2 ≤ q) {K : ℝ} (hK : 0 ≤ K) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (𝒢 : Filtration ℕ mΩ) (δ : ℕ → ℝ) (N : ℕ) (Y : ℕ → Ω → F)
      (A : ℕ → Ω → F → G) (z : F → H) (Φ : ℕ → F → G →L[ℝ] H) (Z : ℕ → Ω → H)
      (g : ℕ → Ω → ℝ) (M : ℝ),
      (∀ k < N, 0 ≤ δ k) → ∑ k ∈ range N, δ k ≤ T →
      Continuous z → (∀ k < N, Continuous (Φ k)) → (∀ k < N, Measurable[𝒢 k] (Y k)) →
      (∀ k < N, ∀ ω, Continuous (A k ω)) → (∀ k < N, ∀ y, Measurable fun ω => A k ω y) →
      (∀ k < N, Indep (⨆ y, MeasurableSpace.comap (fun ω => A k ω y) inferInstance) (𝒢 k) P) →
      (∀ k < N, ∀ y, Integrable (fun ω => A k ω y) P ∧ ∫ ω, A k ω y ∂P = 0) →
      (∀ k < N, ∀ ω, Z k ω = z (Y k ω)) →
      (∀ k < N, ∀ ω, Z (k + 1) ω = Z k ω + Φ k (Y k ω) (A k ω (Y k ω))) →
      MemLp (Z 0) q P →
      (∀ k < N, Measurable[𝒢 k] (g k)) → (∀ k < N, ∀ ω, 0 ≤ g k ω) →
      (∀ k < N, Integrable (fun ω => g k ω ^ q) P) → (∀ k < N, ∫ ω, g k ω ^ q ∂P ≤ M) →
      (∀ k < N, ∀ m : ℕ, m = 2 ∨ m = q → ∀ H' : Ω → ℝ≥0∞, Measurable[𝒢 k] H' →
        ∫⁻ ω, H' ω * ‖Φ k (Y k ω) (A k ω (Y k ω))‖ₑ ^ m ∂P ≤
          ∫⁻ ω, H' ω * (ENNReal.ofReal (K * δ k ^ ((m : ℝ) / 2)) *
            (‖Z k ω‖ₑ ^ m + ‖g k ω‖ₑ ^ m)) ∂P) →
      MemLp (Z N) q P ∧ ∫ ω, ‖Z N ω‖ ^ q ∂P ≤
        C * ((∫ ω, ‖Z 0 ω‖ ^ q ∂P) + (∑ k ∈ range N, δ k) ^ ((q : ℝ) / 2) * M) := by
  let e : H ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ H)) := (stdOrthonormalBasis ℝ H).repr
  obtain ⟨C, hC, hrec⟩ := flowMoment_recursion_le (F := F) (G := G) P (finrank ℝ H) hq hK T
  refine ⟨C, hC, fun 𝒢 δ N Y A z Φ Z g M hδ hsum hz hΦ hY hAc hAm hAi hA0 hZz hZs hZ0 hg hg0 hgi
    hgM hmom => ?_⟩
  let eL : H →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ H)) := e.toContinuousLinearEquiv
  have heL : ∀ v, eL v = e v := fun _ => rfl
  have key := hrec 𝒢 δ N Y A (fun p => e (z p)) (fun k p => eL.comp (Φ k p)) (fun k ω => e (Z k ω))
    g M hδ hsum (e.continuous.comp hz)
    (fun k hk => (ContinuousLinearMap.compL ℝ G H _ eL).continuous.comp (hΦ k hk))
    hY hAc hAm hAi hA0 (fun k _ ω => by rw [hZz k ‹_› ω])
    (fun k hk ω => by simp [hZs k hk ω, heL])
    ((e.toLinearIsometry.lipschitzWith.comp_memLp (map_zero e) hZ0))
    hg hg0 hgi hgM (fun k hk m hm H' hH' => by
      simpa only [ContinuousLinearMap.comp_apply, heL, LinearIsometryEquiv.enorm_map] using
        hmom k hk m hm H' hH')
  refine ⟨?_, ?_⟩
  · have := e.symm.toLinearIsometry.lipschitzWith.comp_memLp (map_zero e.symm) key.1
    simpa [Function.comp_def] using this
  · simpa only [LinearIsometryEquiv.norm_map] using key.2

end MatrixChaos
