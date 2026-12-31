module

public import MatrixChaos.Separable.Mart.Moments
public import MatrixChaos.Frozen.Defs.frob
public import MatrixChaos.Frozen.Defs.kernelK
import MatrixChaos.Separable.Version.Martingale
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Ring

/-! The covariance of a time increment from martingale orthogonality (08:28–32). -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos.Separable

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀} {β : ℝ}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private theorem sepDist_integral_cross (hk₀1 : k₀ 0 = 1) (hE' : IsJointVersion hX β E')
    {r t : ℝ≥0} (hrt : r ≤ t) (x y : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    (∫ ω, E' t ω x i j * E' r ω y i j ∂P) =
      ∫ ω, E' r ω x i j * E' r ω y i j ∂P := by
  let ℱ := augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))
  have hm (z : EuclideanSpace ℝ (Fin d)) :
      Martingale (fun u ω => E' u ω z i j) ℱ P :=
    sepChaos_entry_martingale hX hk₀1 β z
      (fun u => (hE'.1 u).comp (measurable_id.prodMk measurable_const)) (fun u => hE'.2 u z) i j
  let f := fun ω => E' t ω x i j
  let g := fun ω => E' r ω y i j
  have hfg : Integrable (f * g) P :=
    (sepMart_memLp_entry hE' t x i j).integrable_mul (sepMart_memLp_entry hE' r y i j)
  calc
    (∫ ω, (f * g) ω ∂P) = ∫ ω, (P[f * g | ℱ r]) ω ∂P :=
      (integral_condExp (ℱ.le r)).symm
    _ = ∫ ω, E' r ω x i j * g ω ∂P := by
      apply integral_congr_ae
      filter_upwards [condExp_mul_of_stronglyMeasurable_right ((hm y).stronglyMeasurable r)
        hfg ((hm x).integrable t), (hm x).condExp_ae_eq hrt] with ω h₁ h₂
      exact h₁.trans (congrArg (· * g ω) h₂)

/-- Frobenius covariance of the difference of two time slices, with later time first. -/
theorem sepDist_integral_increment (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hE' : IsJointVersion hX β E') {r t : ℝ≥0} (hrt : r ≤ t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    (∫ ω, frob (E' t ω x - E' r ω x) (E' t ω y - E' r ω y) ∂P) =
      d * (Real.exp (β ^ 2 * tensorC σS2 σΩ2 * kernelK k₀ t x y) -
        Real.exp (β ^ 2 * tensorC σS2 σΩ2 * kernelK k₀ r x y)) := by
  have hprod (u v : ℝ≥0) (z w : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
      Integrable (fun ω => E' u ω z i j * E' v ω w i j) P :=
    (sepMart_memLp_entry hE' u z i j).integrable_mul (sepMart_memLp_entry hE' v w i j)
  have hprod' (i j : Fin d) :
      Integrable (fun ω => (E' t ω x i j - E' r ω x i j) *
        (E' t ω y i j - E' r ω y i j)) P :=
    ((sepMart_memLp_entry hE' t x i j).sub (sepMart_memLp_entry hE' r x i j)).integrable_mul
      ((sepMart_memLp_entry hE' t y i j).sub (sepMart_memLp_entry hE' r y i j))
  have hentry (i j : Fin d) :
      (∫ ω, (E' t ω x i j - E' r ω x i j) * (E' t ω y i j - E' r ω y i j) ∂P) =
        (∫ ω, E' t ω x i j * E' t ω y i j ∂P) -
          ∫ ω, E' r ω x i j * E' r ω y i j ∂P := by
    have hcross := sepDist_integral_cross hk₀1 hE' hrt y x i j
    simp_rw [mul_comm (E' t _ y i j), mul_comm (E' r _ y i j)] at hcross
    simp_rw [sub_mul, mul_sub]
    have h₁ := integral_sub (hprod t t x y i j) (hprod t r x y i j)
    have h₂ := integral_sub (hprod r t x y i j) (hprod r r x y i j)
    have h₃ := integral_sub ((hprod t t x y i j).sub (hprod t r x y i j))
      ((hprod r t x y i j).sub (hprod r r x y i j))
    simp only [Pi.sub_apply] at h₁ h₂ h₃
    rw [h₃, h₁, h₂, sepDist_integral_cross hk₀1 hE' hrt x y i j, hcross, sub_self, sub_zero]
  simp_rw [frob_eq_sum_entries, Matrix.sub_apply]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hprod' i j)]
  simp_rw [integral_finsetSum _ (fun j _ => hprod' _ j), hentry, Finset.sum_sub_distrib,
    sepMart_integral_pairing hd hS hΩ hne hk₀ hk₀1 hE']
  ring

end MatrixChaos.Separable
