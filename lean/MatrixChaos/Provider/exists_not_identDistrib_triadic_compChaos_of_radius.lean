module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompLimit
public import MatrixChaos.Frozen.Defs.IsRandomDistribution
public import MatrixChaos.Frozen.Defs.IsTriadicNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2Radius
public import MatrixChaos.Frozen.Defs.alphaDisc
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.mBeta
public import MatrixChaos.Frozen.Defs.matPairing
public import MatrixChaos.Frozen.Defs.testMatrix
public import MatrixChaos.Frozen.Defs.triadicE
import MatrixChaos.Comparisons.CompDisc.Distinct
import MatrixChaos.Composition.Signed.Ibp.DivFree
import MatrixChaos.Frozen.variance_triadic_lower_bound_of_radius
import MatrixChaos.Frozen.integral_matPairing_compLimit_and_ae_divFree

/-! Proof of `MatrixChaos.exists_not_identDistrib_triadic_compChaos_of_radius`: Theorem 5.1(iii) for the last sentence
of (ii) (`sections/11-pf-comparisons.tex:22`). Take `β₁` of `variance_triadic_lower_bound_of_radius`, a nonzero
divergence-free `v` (`exists_divFree_ne_zero`) and a unit vector `e`: every `L²` limit of `⟨v, E_N^disc e⟩`, in
particular `⟨v, M^disc e⟩`, has variance at least that of `∫ v · (m_β⁻¹ e^{β X_0} e)`, which is positive, while
`⟨v, M^comp e⟩ = 0` almost surely (`integral_matPairing_compLimit_and_ae_divFree`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

/-- Theorem 5.1(iii) for the last sentence of (ii) (`sections/11-pf-comparisons.tex:22`): for every kernel in the stated class, `0 < |β| < β₁`, the laws of `M^disc` and `M^comp`
(intensity `γ = β²`) are different (the pairing with `v ⊗ e` of a suitable divergence-free `v`). -/
theorem exists_not_identDistrib_triadic_compChaos_of_radius (hd : 2 ≤ d) (κ₀ : ℝ) :
    ∃ β₁ : ℝ, 0 < β₁ ∧
      ∀ (R : ℝ) (k₀ φ₀ : EuclideanSpace ℝ (Fin d) → ℝ), SatisfiesK2Radius k₀ κ₀ φ₀ R →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        IsTriadicNoise P X (1 / 2) (1 / 2) k₀ → (∀ k, Measurable (Function.uncurry (X k))) →
      ∀ β : ℝ, 0 < |β| → |β| < β₁ →
        (0 < mBeta P X β ∧ alphaDisc P X β < d) ∧
        ∀ Md : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
          (Matrix (Fin d) (Fin d) ℝ) ⊤, IsRandomDistribution Md →
          (∀ Φ : Fin d → Fin d →
              TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
            MemLp (fun ω => matPairing Φ (Md ω)) 2 P ∧
              Tendsto (fun N : ℕ => eLpNorm (fun ω =>
                funPairing (testMatrix Φ) (triadicE P X β N ω) - matPairing Φ (Md ω)) 2 P)
                atTop (𝓝 0)) →
        ∀ Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ, IsIsotropicDivFreeCov Q →
        ∀ {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
          (W : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          IsCompNoise P' W Q →
        ∀ φ : ℝ≥0 → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
          IsCompFlow P' W (fun _ => β ^ 2) φ →
        ∀ Mc : Ω' → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
          (Matrix (Fin d) (Fin d) ℝ) ⊤, IsCompLimit P' φ Mc →
        ∃ Φ : Fin d → Fin d →
            TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
          ¬ IdentDistrib (fun ω => matPairing Φ (Md ω)) (fun ω' => matPairing Φ (Mc ω')) P P' := by
  obtain ⟨β₁, hβ₁, H⟩ := MatrixChaos.variance_triadic_lower_bound_of_radius hd κ₀
  refine ⟨β₁, hβ₁, fun R k₀ φ₀ hK Ω _ P _ X hX hXm β hβ hβ' => ?_⟩
  obtain ⟨hpos, hvar⟩ := H R k₀ φ₀ hK P X hX hXm β hβ hβ'
  refine ⟨hpos, fun Md _ hMd Q hQ Ω' _ P' _ W hW φ hφ Mc hMc => ?_⟩
  obtain ⟨v, hv, hvc, hdiv, hv0⟩ := exists_divFree_ne_zero hd
  let e : Fin d → ℝ := Pi.single ⟨0, by omega⟩ 1
  obtain ⟨h0, -, hlim⟩ := hvar v hv hvc hdiv hv0 e (by simp [e, dotProduct_single])
  have hβ0 : 0 < β ^ 2 := by have := abs_pos.1 hβ; positivity
  exact CompDisc.exists_not_identDistrib hv hvc hdiv e h0 hlim hMd
    (MatrixChaos.integral_matPairing_compLimit_and_ae_divFree hd hQ hW hβ0 hφ hMc).2

end MatrixChaos.Provider
