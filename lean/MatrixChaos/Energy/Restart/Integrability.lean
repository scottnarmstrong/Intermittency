module

public import MatrixChaos.Frozen.Defs.energyDensity
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import MatrixChaos.Separable.Mart.Moments
import Mathlib.MeasureTheory.Integral.Prod

/-! Local integrability of the entries of the energy density. -/

public section

open MeasureTheory Matrix
open scoped NNReal

namespace MatrixChaos.Energy

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- At each time, the energy density has almost surely locally integrable entries. -/
theorem ae_locallyIntegrable_energyDensity (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hE : IsJointVersion hX β E) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ i j, LocallyIntegrable (fun x => energyDensity σS2 σΩ2 β E t ω x i j) volume := by
  let V := EuclideanSpace ℝ (Fin d)
  let μ (n : ℕ) : Measure V := volume.restrict (Metric.closedBall 0 (n : ℝ))
  have hne : (σS2, σΩ2) ≠ (0, 0) := fun h => hS.ne' (congrArg Prod.fst h)
  have h (n : ℕ) (k i j : Fin d) : ∀ᵐ ω ∂P,
      Integrable (fun x => E t ω x k i * E t ω x k j) (μ n) := by
    let : IsFiniteMeasure (μ n) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
    have hm (a : Fin d) := Separable.sepMart_measurable_entry hE t k a
    have hLp (x : V) (a : Fin d) := Separable.sepMart_memLp_entry hE t x k a
    have hi (a : Fin d) : Integrable (fun p : V × Ω => E t p.2 p.1 k a ^ 2) ((μ n).prod P) := by
      refine (integrable_prod_iff ((hm a).pow_const 2).aestronglyMeasurable).2 ⟨?_, ?_⟩
      · exact .of_forall fun x => by
          simp only [pow_two]
          exact (hLp x a).integrable_mul (hLp x a)
      · simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (integrable_const (d * Real.exp (β ^ 2 * tensorC σS2 σΩ2 * t))).mono'
          (((hm a).pow_const 2).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
          (.of_forall fun x => by
            rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
            exact Separable.sepMart_integral_sq_le hd hS.le hΩ hne hk₀ hk₀1 hE t x k a)
    have hprod : Integrable (fun p : V × Ω => E t p.2 p.1 k i * E t p.2 p.1 k j)
        ((μ n).prod P) := by
      refine ((hi i).add (hi j)).mono' ((hm i).mul (hm j)).aestronglyMeasurable
        (.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_le, Pi.add_apply]
      constructor <;> nlinarith [sq_nonneg (E t p.2 p.1 k i + E t p.2 p.1 k j),
        sq_nonneg (E t p.2 p.1 k i - E t p.2 p.1 k j)]
    exact hprod.prod_left_ae
  filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 fun k => ae_all_iff.2 fun i =>
    ae_all_iff.2 fun j => h n k i j] with ω hω i j
  refine locallyIntegrable_iff.2 fun K hK => ?_
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : V)
  obtain ⟨n, hn⟩ := exists_nat_ge r
  refine IntegrableOn.mono_set (t := Metric.closedBall (0 : V) (n : ℝ)) ?_
    (hr.trans (Metric.closedBall_subset_closedBall hn))
  simp only [IntegrableOn, energyDensity, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    transpose_apply]
  exact (integrable_finsetSum _ fun k _ => hω n k i j).const_mul _

end MatrixChaos.Energy
