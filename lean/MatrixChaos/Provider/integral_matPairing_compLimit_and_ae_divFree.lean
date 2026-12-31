module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompLimit
public import MatrixChaos.Frozen.Defs.jacobian
public import MatrixChaos.Frozen.Defs.matPairing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import MatrixChaos.Composition.Signed.Ibp.Bridge
import MatrixChaos.Composition.Signed.Unique.Dense
import MatrixChaos.Composition.Signed.Unique.DivFree
import MatrixChaos.Composition.Signed.Unique.Limits
import MatrixChaos.Composition.Signed.Unique.Mean
import MatrixChaos.Frozen.funPairing_compE_eq_neg_integral

/-! Proof of `MatrixChaos.integral_matPairing_compLimit_and_ae_divFree` (Proposition 3.4(ii), second
sentence). The mean: `⟨Φ, E_t⟩` has the constant mean `∫ tr Φ` (`Unique/Mean`) and converges in
`L²`. The divergence-free part: `⟨v ⊗ e, E_t⟩ = 0` almost surely for every `t`
(`funPairing_compE_eq_neg_integral`), hence `⟨v ⊗ e, M⟩ = 0` almost surely for each pair `(e, v)`; a
countable family dense in the divergence-free pairs (`Unique/Dense`) and linearity in `e` give all
pairs simultaneously. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Proposition 3.4(ii), second sentence: every such `M^comp` satisfies
`E[⟨Φ, M^comp⟩] = ∫ tr Φ(x) dx` for every `Φ`, and almost surely `⟨v, M^comp e⟩ = 0` for all
`e ∈ ℝ^d` and all divergence-free `v ∈ C_c^∞(ℝ^d; ℝ^d)`. -/
theorem integral_matPairing_compLimit_and_ae_divFree (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) {γ : ℝ} (hγ : 0 < γ)
    (hφ : IsCompFlow P W (fun _ => γ) φ)
    {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤} (hM : IsCompLimit P φ M) :
    (∀ Φ : Fin d → Fin d →
        TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      ∫ ω, matPairing Φ (M ω) ∂P = ∫ x, ∑ i, Φ i i x) ∧
    ∀ᵐ ω ∂P, ∀ (e : Fin d → ℝ)
      (v : Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤),
      (∀ x, (jacobian (fun z i => v i z) x).trace = 0) →
        matPairing (fun i j => e j • v i) (M ω) = 0 := by
  refine ⟨fun Φ => integral_eq_of_tendsto_eLpNorm_two
    (F := fun (t : ℝ≥0) ω => funPairing (testMatrix Φ) (compE φ 0 t ω))
    (fun t => (hφ.integrable_and_integral_funPairing_compE hd hQ hW hγ t Φ).1)
    ((hM.2 Φ).1.integrable one_le_two)
    (fun t => (hφ.integrable_and_integral_funPairing_compE hd hQ hW hγ t Φ).2) (hM.2 Φ).2, ?_⟩
  let Z : Set (Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :=
    {Φ | ∃ (k : Fin d) (v : Fin d →
        TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤),
      (∀ x, (jacobian (fun z i => v i z) x).trace = 0) ∧
        Φ = fun i j => (Pi.single k (1 : ℝ) : Fin d → ℝ) j • v i}
  obtain ⟨B, hBZ, hBc, hB⟩ := exists_countable_tests_determine Z
  have hzero : ∀ Φ ∈ Z, ∀ᵐ ω ∂P, matPairing Φ (M ω) = 0 := by
    rintro _ ⟨k, v, hdiv, rfl⟩
    have hF := (funPairing_compE_eq_neg_integral hd hQ hW hγ hφ).mono fun ω h => h.2
    have hΦ : ∀ i j x, (fun i j => (Pi.single k (1 : ℝ) : Fin d → ℝ) j • v i) i j x =
        (fun x i => v i x) x i * (Pi.single k (1 : ℝ) : Fin d → ℝ) j := fun i j x => mul_comm _ _
    have hv : ContDiff ℝ (⊤ : ℕ∞) (fun x i => v i x) := contDiff_pi.2 fun i => (v i).contDiff
    have hvc : HasCompactSupport (fun x i => v i x) :=
      HasCompactSupport.intro (isCompact_iUnion fun i => (v i).hasCompactSupport) fun x hx =>
        funext fun i => image_eq_zero_of_notMem_tsupport fun h => hx (Set.mem_iUnion.2 ⟨i, h⟩)
    have hF0 (t : ℝ≥0) : ∀ᵐ ω ∂P, funPairing (testMatrix
        (fun i j => (Pi.single k (1 : ℝ) : Fin d → ℝ) j • v i)) (compE φ 0 t ω) = 0 := by
      filter_upwards [hF] with ω hω
      rw [funPairing_testMatrix_eq_integral_dotProduct hΦ]
      exact hω t _ _ hv hvc hdiv
    refine ae_eq_of_tendsto_eLpNorm_two (F := fun (t : ℝ≥0) ω => funPairing (testMatrix
        (fun i j => (Pi.single k (1 : ℝ) : Fin d → ℝ) j • v i)) (compE φ 0 t ω))
      (A' := fun _ => 0) (hM.2 _).2 (tendsto_const_nhds.congr fun t => ?_)
    exact ((eLpNorm_eq_zero_iff (by norm_num)).2 ((hF0 t).mono fun ω h => by simpa using h)).symm
  have hall : ∀ᵐ ω ∂P, ∀ Φ ∈ B, matPairing Φ (M ω) = 0 :=
    (ae_ball_iff hBc).2 fun Φ hΦ => hzero Φ (hBZ hΦ)
  filter_upwards [hall] with ω hω e v hdiv
  have hZ := hB (fun Φ => matPairing Φ (M ω)) (RandDist.continuous_matPairing _) hω
  rw [matPairing_vecTensor_eq_sum]
  exact Finset.sum_eq_zero fun k _ => by
    rw [hZ _ ⟨k, v, hdiv, rfl⟩, mul_zero]

end MatrixChaos.Provider
