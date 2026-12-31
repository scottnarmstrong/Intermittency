module

public import MatrixChaos.Separable.Radon1.Aligned
public import MatrixChaos.Frozen.Defs.IsSepChaosLimit
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.tensorC
public import MatrixChaos.Common.RandDist.Test
import MatrixChaos.Separable.Radon1.Correction
import MatrixChaos.Separable.Radon1b.SecondMoment
import MatrixChaos.Common.Euler.MomentsQ.Limit
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The aligned correction vanishes almost surely

Fatou's lemma passes the finite-time estimate to the distributional limit in
Section 8, line 39. The resulting second moments are summable over integer scales.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter TopologicalSpace Metric
open scoped NNReal ENat ENNReal Topology

namespace MatrixChaos.Separable

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {M : Ω → Distribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (Matrix (Fin d) (Fin d) ℝ) ⊤}

omit [IsProbabilityMeasure P] in
private theorem radon_ae_tendsto_zero_of_sq_bound {R : ℕ → Ω → ℝ} {C a : ℝ} (ha : a < 0)
    (h : ∀ k, Integrable (fun ω => R k ω ^ 2) P ∧
      (∫ ω, R k ω ^ 2 ∂P) ≤ C * Real.exp (a * k)) :
    ∀ᵐ ω ∂P, Tendsto (fun k => R k ω) atTop (𝓝 0) := by
  let Q (k : ℕ) (ω : Ω) := ENNReal.ofReal (R k ω ^ 2)
  have hm (k : ℕ) : AEMeasurable (Q k) P := (h k).1.aemeasurable.ennreal_ofReal
  have hr : ENNReal.ofReal (Real.exp a) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1) |>.2
      (Real.exp_lt_one_iff.mpr ha)
  have hs : ∫⁻ ω, ∑' k, Q k ω ∂P ≠ ⊤ := by
    rw [lintegral_tsum hm]
    refine ((ENNReal.tsum_le_tsum (fun k => ?_)).trans_lt
      (b := ∑' k : ℕ, ENNReal.ofReal C * ENNReal.ofReal (Real.exp a) ^ k) ?_).ne
    · rw [show (∫⁻ ω, Q k ω ∂P) = ENNReal.ofReal (∫ ω, R k ω ^ 2 ∂P) from
        (ofReal_integral_eq_lintegral_ofReal (h k).1 (.of_forall fun _ => sq_nonneg _)).symm]
      refine (ENNReal.ofReal_le_ofReal (h k).2).trans_eq ?_
      rw [mul_comm a, Real.exp_nat_mul, ENNReal.ofReal_mul' (by positivity),
        ENNReal.ofReal_pow (Real.exp_pos _).le]
    · rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tsum_geometric_lt_top.mpr hr)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hs] with ω hω
  have hQ := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have hsq : Tendsto (fun k => R k ω ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Q, ENNReal.toReal_zero, ENNReal.toReal_ofReal (sq_nonneg _)]
      using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hQ
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, sub_zero, Real.norm_eq_abs, Real.sqrt_zero]
    using (Real.continuous_sqrt.tendsto 0).comp hsq

/-- Step 1 of Theorem 4.4(iii): the aligned distributional pairing differs from
the coarse Frobenius length by an almost surely vanishing correction. -/
theorem ae_tendsto_radonAligned_correction (hd : 2 ≤ d) (hS : 0 ≤ σS2)
    (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : SatisfiesK2 k₀ 1 φ) (hk₁ : k₀ 0 = 1) (hE : IsJointVersion hX β E)
    (hM : IsSepChaosLimit hX β M) (hα : β ^ 2 * tensorC σS2 σΩ2 < d)
    (hs : ∀ t ω i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => E t ω x i j))
    (hdet : ∀ t ω x, (E t ω x).det ≠ 0)
    (χ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (hχ : ∀ x, |χ x| ≤ 1) (j : ℕ) (hχj : tsupport χ ⊆ RandDist.supportBall d j) :
    let α := β ^ 2 * tensorC σS2 σΩ2
    let R := fun (k : ℕ) ω =>
      matPairing (radonAlignedTest χ (E k ω) (by omega) (hs k ω) (hdet k ω)) (M ω) -
        ∫ x, χ x * frobNorm (E k ω x)
    let C := ((d : ℝ)^5 * ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, ‖z‖ ^ (-α)) *
      volume.real (tsupport χ)
    (∀ k, Integrable (fun ω => R k ω ^ 2) P ∧
      (∫ ω, R k ω ^ 2 ∂P) ≤ C * Real.exp (-(d - α) * k)) ∧
      ∀ᵐ ω ∂P, Tendsto (fun k => R k ω) atTop (𝓝 0) := by
  intro α R C
  have hd' : 0 < d := by omega
  obtain ⟨a, ha, hconv⟩ := exists_tendsto_radonAligned_correction hE hM hd' hs hdet χ j hχj
    (α / 2 + 1) (lt_add_of_pos_right _ zero_lt_one)
  have hbound (k : ℕ) : Integrable (fun ω => R k ω ^ 2) P ∧
      (∫ ω, R k ω ^ 2 ∂P) ≤ C * Real.exp (-(d - α) * k) := by
    let t (n : ℕ) := max (k : ℝ≥0) (a n)
    let F (n : ℕ) (ω : Ω) := funPairing
      (fun x => testMatrix (radonAlignedTest χ (E k ω) hd' (hs k ω) (hdet k ω)) x *
        (E k ω x)ᵀ)
      (fun x => E (t n) ω x * (E k ω x)⁻¹ - 1)
    have hF (n : ℕ) : Integrable (fun ω => F n ω ^ 2) P ∧
        (∫ ω, F n ω ^ 2 ∂P) ≤ C * Real.exp (-(d - α) * k) := by
      simpa only [NNReal.coe_natCast] using integral_radonAligned_correction_sq_le
        hd hS hΩ hne hk hk₁ hE hα hs hdet χ hχ (s := (k : ℝ≥0)) (t := t n)
        (le_max_left _ _)
    have hc : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω ^ 2) atTop (𝓝 (R k ω ^ 2)) := by
      filter_upwards [hconv] with ω hω
      apply ((hω (k : ℝ≥0)).pow 2).congr'
      filter_upwards [ha.eventually (eventually_ge_atTop (k : ℝ≥0))] with n hn
      simp only [F, t, max_eq_right hn]
    exact integrable_integral_le_of_ae_tendsto (fun n => (hF n).1)
      (fun _ => .of_forall fun _ => sq_nonneg _)
      (aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hF n).1.aestronglyMeasurable) hc)
      (.of_forall fun _ => sq_nonneg _) hc (fun n => (hF n).2) tendsto_const_nhds
  exact ⟨hbound, radon_ae_tendsto_zero_of_sq_bound (neg_neg_of_pos (sub_pos.mpr hα)) hbound⟩

end MatrixChaos.Separable
