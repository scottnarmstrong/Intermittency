module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.IsCompLimit
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepChaosLimit
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2Radius
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.matPairing
public import MatrixChaos.Frozen.Defs.testMatrix
import MatrixChaos.Comparisons.CompDiv.Main
import MatrixChaos.Frozen.variance_sepChaos_lower_bound_of_radius
import MatrixChaos.Frozen.integral_matPairing_compLimit_and_ae_divFree

/-! Proof of `MatrixChaos.exists_not_identDistrib_sepChaos_compChaos_of_radius`: Theorem 5.1(i), last sentence with
(K2) replaced by its radius variant (`sections/11-pf-comparisons.tex:11-22`): the variance lower bound for the
separable chaos against the almost sure vanishing of the divergence-free pairings of the composition chaos
(`MatrixChaos.Comparisons.not_identDistrib_sepChaos_compChaos_of_variance`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

theorem exists_not_identDistrib_sepChaos_compChaos_of_radius (hd : 2 ≤ d) {β : ℝ} (hβ : β ≠ 0) (R : ℝ)
    {k₀ φ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2Radius k₀ 1 φ₀ R)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E')
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hQ : IsIsotropicDivFreeCov Q)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hW : IsCompNoise P' W Q)
    {φ : ℝ≥0 → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : IsCompFlow P' W (fun _ => β ^ 2) φ) :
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
        ¬ IdentDistrib (fun ω => matPairing Φ (M ω)) (fun ω' => matPairing Φ (Mc ω')) P P') :=
  Comparisons.not_identDistrib_sepChaos_compChaos_of_variance hd hX hE' hβ hQ hW hφ
    (fun _ he _ hv hvc hdiv hv0 =>
      let h := variance_sepChaos_lower_bound_of_radius hd hβ R hk₀ hX hE' he hv hvc hdiv hv0
      ⟨fun t ht => (h.1 t ht).2.trans_le (h.1 t ht).1, h.2⟩)
    (fun _ hMc =>
      (integral_matPairing_compLimit_and_ae_divFree hd hQ hW (sq_pos_of_ne_zero hβ) hφ hMc).2)

end MatrixChaos.Provider
