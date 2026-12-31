module

public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.IsCompLimit
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepChaosLimit
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.matPairing
public import MatrixChaos.Frozen.Defs.testMatrix
public import Mathlib.Probability.IdentDistrib
import MatrixChaos.Comparisons.CompDiv.Pairing
import MatrixChaos.Common.RandDist.Test
import MatrixChaos.Composition.Signed.Ibp.Bridge
import MatrixChaos.Composition.Signed.Ibp.DivFree
import MatrixChaos.Composition.Signed.Ibp.Variance
import MatrixChaos.Frozen.funPairing_compE_eq_neg_integral
import Mathlib.Probability.Moments.Variance

/-! # The two chaoses differ on divergence-free fields

Theorem 5.1(i), last sentence, proof at `sections/11-pf-comparisons.tex:11-22`: the pairing
`∫ v · (E_t e)` of the separable chaos has positive variance (hypothesis `hvar`, the lower bound of
the variance, which differs between (K2) and its radius variant), while that of the composition
chaos vanishes almost surely (by integration by parts, and `hcomp` for the limit). The same
statement therefore serves both proofs.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Comparisons

variable {d : ℕ}

/-- The comparison of Theorem 5.1(i) from the variance lower bound `hvar` for the separable chaos
(all `e` and `v`) and the a.s. vanishing `hcomp` of the divergence-free pairings of every limit
`M^comp`. -/
theorem not_identDistrib_sepChaos_compChaos_of_variance (hd : 2 ≤ d) {β : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') (hβ : β ≠ 0)
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hQ : IsIsotropicDivFreeCov Q)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hW : IsCompNoise P' W Q)
    {φ : ℝ≥0 → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : IsCompFlow P' W (fun _ => β ^ 2) φ)
    (hvar : ∀ e : Fin d → ℝ, e ⬝ᵥ e = 1 → ∀ v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) v → HasCompactSupport v → (∀ x, (jacobian v x).trace = 0) → v ≠ 0 →
      (∀ t : ℝ≥0, 0 < t → 0 < variance (fun ω => ∫ x, v x ⬝ᵥ (E' t ω x *ᵥ e)) P) ∧
      (β ^ 2 < d → ∀ Z : Ω → ℝ, MemLp Z 2 P →
        Tendsto (fun t : ℝ≥0 => eLpNorm (fun ω => (∫ x, v x ⬝ᵥ (E' t ω x *ᵥ e)) - Z ω) 2 P)
          atTop (𝓝 0) → 0 < variance Z P))
    (hcomp : ∀ Mc : Ω' → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
        (Matrix (Fin d) (Fin d) ℝ) ⊤, IsCompLimit P' φ Mc → ∀ᵐ ω' ∂P',
      ∀ (e : Fin d → ℝ)
        (v : Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤),
        (∀ x, (jacobian (fun z i => v i z) x).trace = 0) →
          matPairing (fun i j => e j • v i) (Mc ω') = 0) :
    (∀ t : ℝ≥0, 0 < t → ∃ Φ : Fin d → Fin d →
        TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      ¬ IdentDistrib (fun ω => funPairing (testMatrix Φ) (E' t ω))
        (fun ω' => funPairing (testMatrix Φ) (compE φ 0 t ω')) P P') ∧
    (β ^ 2 < d →
      ∀ M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
        (Matrix (Fin d) (Fin d) ℝ) ⊤, IsSepChaosLimit hX β M →
      ∀ Mc : Ω' → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
        (Matrix (Fin d) (Fin d) ℝ) ⊤, IsCompLimit P' φ Mc →
      ∃ Φ : Fin d → Fin d →
          TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
        ¬ IdentDistrib (fun ω => matPairing Φ (M ω)) (fun ω' => matPairing Φ (Mc ω')) P P') := by
  obtain ⟨v, hv, hvc, hdiv, hv0⟩ := exists_divFree_ne_zero hd
  let e : Fin d → ℝ := Pi.single ⟨0, by lia⟩ 1
  have he : e ⬝ᵥ e = 1 := by simp [e]
  obtain ⟨hvar1, hvar2⟩ := hvar e he v hv hvc hdiv hv0
  have hγ : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
  have hibp := (funPairing_compE_eq_neg_integral hd hQ hW hγ hφ).mono fun _ h => h.2
  let v' : Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ :=
    fun i => ⟨fun x => v x i, contDiff_pi.1 hv i, hvc.comp_left (g := fun u : Fin d → ℝ => u i) rfl,
      Set.subset_univ _⟩
  let Ψ : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ :=
    fun i j => e j • v' i
  have hΨ : ∀ i j x, Ψ i j x = v x i * e j := fun i j x => by
    change e j * v x i = _
    exact mul_comm _ _
  refine ⟨fun t ht => ⟨Ψ, not_identDistrib_of_variance_pos_of_ae_eq_zero ?_ ?_⟩, fun hβd M hM Mc hMc => ?_⟩
  · simp only [funPairing_testMatrix_eq_integral_dotProduct hΨ]
    exact hvar1 t ht
  · filter_upwards [hibp] with ω' h
    rw [funPairing_testMatrix_eq_integral_dotProduct hΨ]
    exact h t e v hv hvc hdiv
  have hlim := tendsto_eLpNorm_funPairing_sub_matPairing hX hE' hM Ψ
  have hYm (t : ℝ≥0) : AEStronglyMeasurable (fun ω => funPairing (testMatrix Ψ) (E' t ω)) P :=
    (RandDist.measurable_funPairing (hE'.1 t) Ψ).aestronglyMeasurable
  have hZL : MemLp (fun ω => matPairing Ψ (M ω)) 2 P := by
    obtain ⟨t, h1, h2⟩ := ((eventually_ge_atTop (1 : ℝ≥0)).and
      (hlim.eventually_lt_const zero_lt_one)).exists
    have hpos : 0 < variance (fun ω => funPairing (testMatrix Ψ) (E' t ω)) P := by
      simp only [funPairing_testMatrix_eq_integral_dotProduct hΨ]
      exact hvar1 t (lt_of_lt_of_le one_pos h1)
    have hYL : MemLp (fun ω => funPairing (testMatrix Ψ) (E' t ω)) 2 P := by
      refine (evariance_lt_top_iff_memLp (hYm t)).1 (lt_top_iff_ne_top.2 fun h => ?_)
      simp [variance, h] at hpos
    have hD : MemLp (fun ω => funPairing (testMatrix Ψ) (E' t ω) - matPairing Ψ (M ω)) 2 P :=
      lt_trans h2 ENNReal.one_lt_top
    have := hYL.sub hD
    convert this using 1
    funext ω
    simp
  have hvZ := hvar2 hβd _ hZL (by simpa only [funPairing_testMatrix_eq_integral_dotProduct hΨ] using hlim)
  refine ⟨Ψ, not_identDistrib_of_variance_pos_of_ae_eq_zero hvZ ?_⟩
  filter_upwards [hcomp Mc hMc] with ω' h
  exact h e v' hdiv

end MatrixChaos.Comparisons
