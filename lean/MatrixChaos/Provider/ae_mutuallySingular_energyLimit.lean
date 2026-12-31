module

public import MatrixChaos.Frozen.Defs.energyExponent
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
import MatrixChaos.Energy.Sing.Directional
import MatrixChaos.Frozen.exists_isJointVersion_sepChaos
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Kernel.K2

/-! Proof of `MatrixChaos.ae_mutuallySingular_energyLimit`: Theorem 4.5(v), second sentence: under (K2), `σ_S² > 0`,
`β ≠ 0` and `a_E < 2d`, `𝓜_∞` is almost surely singular with respect to Lebesgue measure. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 4.5(v), second sentence: under (K2), `σ_S² > 0`, `β ≠ 0` and `a_E < 2d`, almost
surely `𝓜_∞` is singular with respect to the Lebesgue measure (equivalently, so is its trace). -/
theorem ae_mutuallySingular_energyLimit (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (haE : energyExponent d σS2 β < 2 * d) {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) :
    ∀ᵐ ω ∂P, ν ω ⟂ₘ volume := by
  obtain ⟨E, _, hE⟩ := exists_isJointVersion_sepChaos hd hS.le hΩ
    (fun h => hS.ne' (congrArg Prod.fst h)) (hk₀.satisfiesK1 hd) (Kernel.k2_apply_zero hk₀) hX β
  let V := EuclideanSpace ℝ (Fin d)
  let D (n : ℕ) := Metric.closedBall (0 : V) (n : ℝ)
  have hD (n : ℕ) : MeasurableSet (D n) := Metric.isClosed_closedBall.measurableSet
  have hae (n : ℕ) (i : Fin d) :=
    Energy.ae_energyLimit_diagonal_restrict_singular hd hS hΩ hk₀ hβ haE hν hE
      (hD n) Metric.isBounded_closedBall i
  filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 (hae n)] with ω hω
  let κ (n : ℕ) (i : Fin d) :=
    ((ν ω).restrict (D n)).withDensity fun x => ENNReal.ofReal (dens ω x i i)
  have htrace (n : ℕ) : (ν ω).restrict (D n) = Measure.sum (κ n) := by
    have h := hν.1 ω
    have hweight : (∑' i : Fin d, fun x => ENNReal.ofReal (dens ω x i i)) =
        (1 : V → ℝ≥0∞) := by
      funext x
      rw [tsum_fintype, Finset.sum_apply, ← ENNReal.ofReal_sum_of_nonneg
        (fun i _ => (h.posSemidef x).diag_nonneg)]
      change ENNReal.ofReal (dens ω x).trace = 1
      rw [h.trace_eq_one x, ENNReal.ofReal_one]
    rw [← withDensity_tsum (fun i => (h.measurable.eval.eval (a := i)).ennreal_ofReal), hweight,
      withDensity_one]
  have hsing (n : ℕ) : (ν ω).restrict (D n) ⟂ₘ volume := by
    rw [htrace n, Measure.MutuallySingular.sum_left]
    exact hω n
  refine (Measure.MutuallySingular.sum_left.2 hsing).mono ?_ le_rfl
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.sum_apply _ hA]
  simp_rw [Measure.restrict_apply hA]
  calc
    (ν ω) A = (ν ω) (⋃ n : ℕ, A ∩ D n) :=
      congrArg (ν ω) (Metric.iUnion_inter_closedBall_nat A (0 : V)).symm
    _ ≤ _ := measure_iUnion_le (fun n : ℕ => A ∩ D n)

end MatrixChaos.Provider
