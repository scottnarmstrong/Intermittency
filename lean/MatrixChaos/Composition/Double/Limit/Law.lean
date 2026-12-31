module

public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Composition.BackProv.Measurable
import MatrixChaos.Composition.Law.JacobianG.CompE
import MatrixChaos.Frozen.integral_frobNorm_rpow_brownianSL_le
import Mathlib.Algebra.Order.Chebyshev

/-! # Uniform moments of the composition chaos

`E_t(x)` has the law of `𝐅_{γ t}` (`identDistrib_compE_brownianSL`), so `E |E_t(x)|_F^q ≤
d^{q/2} e^{q(q-1) γ t/2}`, and `E (1 + ∑ᵢ |E_{t_i}(x_i)|_F)^k` is bounded uniformly in `γ` as long
as `γ t_i ≤ Λ` (`sections/07-pf-composition.tex:71`, `E_{u_i}(x_i) ≐ 𝐅_{γ u_i}`, `(e.bm.moments)`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d m : ℕ}

private theorem one_add_sum_pow_le (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) (n : ℕ) :
    (1 + ∑ i, a i) ^ (n + 1) ≤ ((m : ℝ) + 1) ^ n * (1 + ∑ i, a i ^ (n + 1)) := by
  have h := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Fin (m + 1))))
    (f := (Fin.cons (1 : ℝ) a : Fin (m + 1) → ℝ))
    (fun j _ => by refine Fin.cases ?_ (fun i => ?_) j <;> simp [ha]) n
  simpa [Fin.sum_univ_succ] using h

/-- Moments of `(1 + ∑ᵢ |X_i|_F)^k` from moments of the entries. -/
theorem integrable_one_add_sum_frobNorm_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Fin m → Matrix (Fin d) (Fin d) ℝ}
    (hm : ∀ i, AEMeasurable (fun ω => frobNorm (X ω i)) P) {n : ℕ}
    (hi : ∀ i, Integrable (fun ω => frobNorm (X ω i) ^ (n + 1)) P) :
    Integrable (fun ω => (1 + ∑ i, frobNorm (X ω i)) ^ (n + 1)) P ∧
      ∫ ω, (1 + ∑ i, frobNorm (X ω i)) ^ (n + 1) ∂P ≤
        ((m : ℝ) + 1) ^ n * (1 + ∑ i, ∫ ω, frobNorm (X ω i) ^ (n + 1) ∂P) := by
  have hmeas : AEStronglyMeasurable (fun ω => (1 + ∑ i, frobNorm (X ω i)) ^ (n + 1)) P :=
    ((aemeasurable_const.fun_add (Finset.aemeasurable_fun_sum _ fun i _ => hm i)).pow_const _).aestronglyMeasurable
  have hbd (ω : Ω) := one_add_sum_pow_le (fun i => frobNorm (X ω i)) (fun _ => frobNorm_nonneg _) n
  have hint : Integrable (fun ω => ((m : ℝ) + 1) ^ n * (1 + ∑ i, frobNorm (X ω i) ^ (n + 1))) P :=
    ((integrable_const (1 : ℝ)).add (integrable_finsetSum _ fun i _ => hi i)).const_mul _
  have h0 (ω : Ω) : 0 ≤ (1 + ∑ i, frobNorm (X ω i)) ^ (n + 1) :=
    pow_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => frobNorm_nonneg _)) _
  refine ⟨hint.mono' hmeas (Eventually.of_forall fun ω => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (h0 ω)]
    exact hbd ω
  · refine (integral_mono_of_nonneg (Eventually.of_forall h0) hint
      (Eventually.of_forall hbd)).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => hi i),
      integral_finsetSum _ fun i _ => hi i]
    simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [hP : IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- The Brownian moment bound at the integrated intensity. -/
theorem integral_frobNorm_rpow_compE_le_of_continuous (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {g : ℝ≥0 → ℝ} (hg : Continuous g) (hg0 : ∀ r, 0 ≤ g r)
    (hφ : IsCompFlow P W g φ)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ} (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    {q : ℝ} (hq : 2 ≤ q) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω => frobNorm (compE φ 0 t ω x) ^ q) P ∧
      ∫ ω, frobNorm (compE φ 0 t ω x) ^ q ∂P ≤
        (d : ℝ) ^ (q / 2) * Real.exp (q * (q - 1) * (∫ r in (0 : ℝ)..t, g r.toNNReal) / 2) := by
  have hid := (identDistrib_compE_brownianSL_of_continuous hd hQ hW hg hg0 hφ hG₀ (zero_le (a := t)) x).comp
    (continuous_frobNorm_rpow (d := d) (by linarith : 0 ≤ q)).measurable
  let T := ∫ r in (0 : ℝ)..t, g r.toNNReal
  have hT : 0 ≤ T := intervalIntegral.integral_nonneg t.coe_nonneg (fun r _ => hg0 r.toNNReal)
  obtain ⟨hi, hb⟩ := integral_frobNorm_rpow_brownianSL_le hd hG₀ hq T.toNNReal
  refine ⟨(fun _ : IsProbabilityMeasure P => hid.integrable_iff.2 hi) hP, ?_⟩
  have h := hid.integral_eq
  simp only [Function.comp_def] at h
  rw [h]
  simpa only [Real.coe_toNNReal _ hT, T, NNReal.coe_zero] using hb

/-- Uniform moments of tuples of composition matrices with bounded integrated intensities. -/
theorem integral_one_add_sum_frobNorm_compE_le_of_continuous {m : ℕ} (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) {g : ℝ≥0 → ℝ} (hg : Continuous g)
    (hg0 : ∀ r, 0 ≤ g r) (hφ : IsCompFlow P W g φ)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ} (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (t : Fin m → ℝ≥0) (k : ℕ) {Λ : ℝ}
    (hΛ : ∀ i, ∫ r in (0 : ℝ)..(t i), g r.toNNReal ≤ Λ) :
    Integrable (fun ω => (1 + ∑ i, frobNorm (compE φ 0 (t i) ω (x i))) ^ k) P ∧
      ∫ ω, (1 + ∑ i, frobNorm (compE φ 0 (t i) ω (x i))) ^ k ∂P ≤
        ((m : ℝ) + 1) ^ (k + 1) * (1 + m * ((d : ℝ) ^ (((k + 2 : ℕ) : ℝ) / 2) *
          Real.exp (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * Λ / 2))) := by
  have hq : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hmi (i : Fin m) := integral_frobNorm_rpow_compE_le_of_continuous hd hQ hW hg hg0 hφ hG₀ hq (t i) (x i)
  have hmeas (i : Fin m) : AEMeasurable (fun ω => frobNorm (compE φ 0 (t i) ω (x i))) P := by
    have := (continuous_frobNorm_rpow (d := d) zero_le_one).measurable.comp
      (hφ.measurable_compE (zero_le (a := t i)) (x i))
    simpa [Function.comp_def] using this.aemeasurable
  have hi (i : Fin m) : Integrable (fun ω => frobNorm (compE φ 0 (t i) ω (x i)) ^ (k + 1 + 1)) P := by
    have := (hmi i).1
    simpa only [← Real.rpow_natCast] using this
  obtain ⟨h1, h2⟩ := integrable_one_add_sum_frobNorm_pow (X := fun ω i => compE φ 0 (t i) ω (x i))
    hmeas (n := k + 1) hi
  have hb (ω : Ω) : (1 + ∑ i, frobNorm (compE φ 0 (t i) ω (x i))) ^ k ≤
      (1 + ∑ i, frobNorm (compE φ 0 (t i) ω (x i))) ^ (k + 1 + 1) :=
    pow_le_pow_right₀ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => frobNorm_nonneg _))
      (by omega)
  have h0 (ω : Ω) : 0 ≤ (1 + ∑ i, frobNorm (compE φ 0 (t i) ω (x i))) ^ k :=
    pow_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => frobNorm_nonneg _)) _
  refine ⟨h1.mono' (((aemeasurable_const.fun_add (Finset.aemeasurable_fun_sum _ fun i _ => hmeas i)).pow_const
    _).aestronglyMeasurable) (Eventually.of_forall fun ω => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (h0 ω)]
    exact hb ω
  · refine (integral_mono_of_nonneg (Eventually.of_forall h0) h1 (Eventually.of_forall hb)).trans
      (h2.trans ?_)
    refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)
    calc ∑ i, ∫ ω, frobNorm (compE φ 0 (t i) ω (x i)) ^ (k + 1 + 1) ∂P
        ≤ ∑ _i : Fin m, (d : ℝ) ^ (((k + 2 : ℕ) : ℝ) / 2) *
            Real.exp (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * Λ / 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := (hmi i).2
          simp only [Real.rpow_natCast] at this
          refine this.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
          have hq1 : 0 ≤ ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) := by nlinarith
          have := mul_le_mul_of_nonneg_left (hΛ i) hq1
          nlinarith [this]
      _ = _ := by simp


/-- The tuple `(E_{t_i}(x_i))_i` has moments of all orders, bounded uniformly in `γ` if
`γ t_i ≤ Λ`. -/
theorem integral_one_add_sum_frobNorm_compE_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {γ : ℝ} (hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ} (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (t : Fin m → ℝ≥0) (k : ℕ) {Λ : ℝ}
    (hΛ : ∀ i, γ * t i ≤ Λ) :
    Integrable (fun ω => (1 + ∑ i, frobNorm (compE φ 0 (t i) ω (x i))) ^ k) P ∧
      ∫ ω, (1 + ∑ i, frobNorm (compE φ 0 (t i) ω (x i))) ^ k ∂P ≤
        ((m : ℝ) + 1) ^ (k + 1) * (1 + m * ((d : ℝ) ^ (((k + 2 : ℕ) : ℝ) / 2) *
          Real.exp (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * Λ / 2))) := by
  apply integral_one_add_sum_frobNorm_compE_le_of_continuous hd hQ hW continuous_const
    (fun _ => hγ.le) hφ hG₀ x t k
  intro i
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm (t i : ℝ)] using hΛ i

end MatrixChaos
