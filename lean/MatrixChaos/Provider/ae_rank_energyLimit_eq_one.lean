module

public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
import MatrixChaos.Energy.Rank.Decay
import MatrixChaos.Frozen.exists_isContJointVersion_sepChaos
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Kernel.K2
import MatrixChaos.Separable.XVersion.Version
import Mathlib.Topology.UrysohnsLemma

/-! Proof of `MatrixChaos.ae_rank_energyLimit_eq_one` (Theorem 4.5(vi)). -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal CompactlySupported

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 4.5(vi): under (K2), `σ_S² > 0` and `β ≠ 0`, almost surely the density of `𝓜_∞` with
respect to its trace `tr 𝓜_∞` is a matrix of rank one at `tr 𝓜_∞`-almost every point. -/
theorem ae_rank_energyLimit_eq_one (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂(ν ω), (dens ω x).rank = 1 :=
  by
    have hk := SatisfiesK2.satisfiesK1 hd hk₀
    have hk1 := Kernel.k2_apply_zero hk₀
    have hne : (σS2, σΩ2) ≠ (0, 0) := fun h => hS.ne' (congrArg Prod.fst h)
    obtain ⟨E, hE⟩ := exists_isContJointVersion_sepChaos hd hS.le hΩ hne hk hk1 hX β
    obtain ⟨A, hA, hAc⟩ := Separable.exists_isJointVersion_continuous hk₀ hX β
    let V := EuclideanSpace ℝ (Fin d)
    have hχ (n : ℕ) : ∃ f : C_c(V, ℝ), (∀ x, 0 ≤ f x) ∧
        ∀ x ∈ Metric.closedBall (0 : V) (n : ℝ), f x = 1 := by
      obtain ⟨f, hf, _, hfs, hfr⟩ :=
        exists_continuous_one_zero_of_isCompact (isCompact_closedBall (0 : V) (n : ℝ))
          isClosed_empty (Set.disjoint_empty _)
      exact ⟨⟨f, hfs⟩, fun x => (hfr x).1, fun x hx => hf hx⟩
    choose χ hχ₀ hχ₁ using hχ
    have hzero (e : Fin 2 → Fin d) (n : ℕ) :
        ∀ᵐ ω ∂P, ∀ᵐ x ∂ν ω, χ n x * Energy.principalArea e (dens ω x) = 0 := by
      by_cases he : Function.Injective e
      · filter_upwards [Energy.ae_lintegral_principalArea_eq_zero hd hS hΩ hk₀ hβ hE hA hAc
          hν he (χ n) (hχ₀ n)] with ω hω
        have hm : Measurable (fun x => ENNReal.ofReal (χ n x * Energy.principalArea e (dens ω x))) :=
          ((χ n).continuous.measurable.mul
            ((Energy.continuous_principalArea e).measurable.comp (hν.1 ω).measurable)).ennreal_ofReal
        filter_upwards [(lintegral_eq_zero_iff hm).1 hω] with x hx
        exact le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (mul_nonneg (hχ₀ n x) (Real.sqrt_nonneg _))
      · have heq : e 0 = e 1 := by
          by_contra hn
          apply he
          intro a b hab
          fin_cases a <;> fin_cases b
          · rfl
          · exact (hn hab).elim
          · exact (hn hab.symm).elim
          · rfl
        exact .of_forall fun ω => .of_forall fun x => by
          simp only [Energy.principalArea, Matrix.det_fin_two, Matrix.submatrix_apply, heq,
            sub_self, Real.sqrt_zero, mul_zero]
    filter_upwards [ae_all_iff.2 fun e => ae_all_iff.2 (hzero e)] with ω hω
    filter_upwards [ae_all_iff.2 fun e => ae_all_iff.2 (hω e)] with x hx
    apply Energy.rank_eq_one_of_principalArea_eq_zero ((hν.1 ω).posSemidef x)
      ((hν.1 ω).trace_eq_one x)
    intro e
    obtain ⟨n, hn⟩ := exists_nat_ge (dist x (0 : V))
    simpa only [hχ₁ n x hn, one_mul] using hx e n

end MatrixChaos.Provider
