module

public import AnomalousScaling.Frozen.Defs.cube
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import MatrixChaos.Frozen.Defs.partitionExponent
public import ScalarMultifractal.Frozen.Defs.cubeCells
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Frozen.cubeCells_measurableSet
public import ScalarMultifractal.Frozen.cubeCells_nonempty
import MatrixChaos.Spectra.Variational.Power

/-! # No quadratic negative branch (Proposition 9.15)

Source: `sections/09-thin.tex:192-199`. The sums `∑_Q μ(Q)^q` satisfy a power inequality in the order, so
`T_N(q)/q` cannot increase as `q → -∞`, while `T₀(q)/q` increases there beyond `-√(d/a)`. -/

public section

open MeasureTheory Filter Topology Homogenization
open AnomalousScaling MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal

/-- The partition exponents at two orders `q r` and `q`, `r ≥ 1`, in `EReal`. -/
private theorem mul_partitionExponent_le {X : Type*} [MeasurableSpace X] (μ : Measure X) (𝒬 : Finset (Set X))
    {N : ℕ} (hN : 0 < N) (h𝒬 : 𝒬.Nonempty) (hB : ∀ Q ∈ 𝒬, MeasurableSet Q) {q q' r : ℝ} (hq : q ≠ 0)
    (hq' : q' ≠ 0) (hr : 1 ≤ r) (h : q' = q * r) :
    (r : EReal) * partitionExponent μ q 𝒬 N hN hq h𝒬 hB ≤ partitionExponent μ q' 𝒬 N hN hq' h𝒬 hB := by
  subst h
  have h1 := ENNReal.log_le_log (Spectra.sum_partition_rpow_le 𝒬 (μ ·) q r hr)
  rw [ENNReal.log_rpow] at h1
  rw [partitionExponent, partitionExponent, EReal.mul_div, mul_neg]
  exact EReal.div_le_div_right_of_nonneg
    (EReal.coe_nonneg.2 (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos (by norm_num)).le))
    (EReal.neg_le_neg_iff.2 h1)

/-- **Proposition 9.15 (no quadratic negative branch, `09-thin.tex:192–199`).** Let `γ > 0`, let `A` be one
realization `M_γ(ω)` of an energy measure (any vector measure with positive semidefinite values), and let
`μ = τ` (`s = none`) or `μ = μ_ξ` (`s = some ξ`). With `T_N(q) = T_N(q; μ, A_*)`, `N = k + 2 ≥ 2`, as in
`thin_negative_orders`, and `T₀(q) = d(q - 1) - a q (q - 1)`:
* for all `q₂ < q₁ < 0` and all `N`, `T_N(q₂) ≥ (q₂/q₁) T_N(q₁)`;
* `T_N(q)` does not converge to `T₀(q)` at two distinct orders `q₂ < q₁ ≤ -√(d/a)`;
* if `T_N(q_c) → T₀(q_c)` at `q_c = -√(d/a) < 0`, then `liminf_N T_N(q) ≥ T₀(q) + a (q - q_c)²` for every
  `q < q_c`.

The statement is deterministic, so it holds for every law, every `γ ∈ (0, γ_A]` and every realization with
positive semidefinite values. The printed condition `μ(A_*) > 0` is not needed: if some cell has mass
zero, then `T_N(q) = -∞` for every `q < 0`. -/
theorem no_quadratic_negative_branch (d : ℕ) (hd : 2 ≤ d) (γ : ℝ) (hγ : 0 < γ)
    (A : VectorMeasure (Vec d) (Mat d)) (hA : ∀ E, MeasurableSet E → (A E).PosSemidef)
    (s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) :
    let a : ℝ := 2 * γ / ((d : ℝ) + 2)
    let T0 : ℝ → ℝ := fun q ↦ d * (q - 1) - a * q * (q - 1)
    let T : (q : ℝ) → q < 0 → ℕ → EReal := fun q hq k ↦ partitionExponent (energyMeasureOf s A hA) q
      (cubeCells 0 (-2) (-((k : ℤ) + 2)) (by omega)) (k + 2) (by omega) hq.ne
      (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)
    (∀ (q2 q1 : ℝ) (h2 : q2 < 0) (h1 : q1 < 0), q2 < q1 → ∀ k : ℕ,
      ((q2 / q1 : ℝ) : EReal) * T q1 h1 k ≤ T q2 h2 k) ∧
    (∀ (q2 q1 : ℝ) (h2 : q2 < 0) (h1 : q1 < 0), q2 < q1 → q1 ≤ -√(d / a) →
      ¬ (Tendsto (T q2 h2) atTop (𝓝 (T0 q2 : EReal)) ∧ Tendsto (T q1 h1) atTop (𝓝 (T0 q1 : EReal)))) ∧
    ∃ hc : -√(d / a) < 0, Tendsto (T (-√(d / a)) hc) atTop (𝓝 (T0 (-√(d / a)) : EReal)) →
      ∀ (q : ℝ) (hq : q < 0), q < -√(d / a) →
        ((T0 q + a * (q - -√(d / a)) ^ 2 : ℝ) : EReal) ≤ liminf (T q hq) atTop := by
  intro a T0 T
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have ha : 0 < a := by positivity
  have hc : 0 < √(d / a) := Real.sqrt_pos.2 (by positivity)
  have hc2 : a * √(d / a) ^ 2 = d := by rw [Real.sq_sqrt (by positivity)]; field_simp
  have key (q2 q1 : ℝ) (h2 : q2 < 0) (h1 : q1 < 0) (h : q2 < q1) (k : ℕ) :
      ((q2 / q1 : ℝ) : EReal) * T q1 h1 k ≤ T q2 h2 k :=
    mul_partitionExponent_le _ _ _ _ _ h1.ne h2.ne ((one_le_div_of_neg h1).2 h.le)
      (mul_div_cancel₀ _ h1.ne).symm
  -- the limit at `q₁` bounds the lower limit at `q₂`
  have hlim (q2 q1 : ℝ) (h2 : q2 < 0) (h1 : q1 < 0) (h : q2 < q1)
      (ht : Tendsto (T q1 h1) atTop (𝓝 (T0 q1 : EReal))) :
      ((q2 / q1 * T0 q1 : ℝ) : EReal) ≤ liminf (T q2 h2) atTop := by
    rw [EReal.coe_mul, ← ht.liminf_eq, ← EReal.liminf_const_mul_of_nonneg_of_ne_top
      (EReal.coe_nonneg.2 (div_nonneg_of_nonpos h2.le h1.le)) (EReal.coe_ne_top _)]
    exact liminf_le_liminf (.of_forall fun k ↦ key q2 q1 h2 h1 h k)
  refine ⟨key, fun q2 q1 h2 h1 h hq1 ⟨t2, t1⟩ ↦ ?_, neg_neg_of_pos hc, fun ht q hq hqc ↦ ?_⟩
  · have h3 := hlim q2 q1 h2 h1 h t1
    rw [t2.liminf_eq, EReal.coe_le_coe_iff] at h3
    have e : q2 / q1 * T0 q1 - T0 q2 = (q1 - q2) * (a * (q2 * q1) - d) / -q1 := by
      have := h1.ne
      simp only [T0]
      field_simp
      ring
    have h4 : √(d / a) ^ 2 < q2 * q1 := by nlinarith
    have h5 : d < a * (q2 * q1) := hc2 ▸ mul_lt_mul_of_pos_left h4 ha
    have h6 : 0 < (q1 - q2) * (a * (q2 * q1) - d) / -q1 :=
      div_pos (mul_pos (sub_pos.2 h) (sub_pos.2 h5)) (neg_pos.2 h1)
    linarith
  · refine (EReal.coe_le_coe_iff.2 (le_of_eq ?_)).trans (hlim q _ hq (neg_neg_of_pos hc) hqc ht)
    simp only [T0]
    rw [← mul_right_inj' hc.ne']
    field_simp
    linear_combination (√(d / a) + q) * hc2

end ScalarMultifractal
