module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import IntermittentField.Inviscid.MeasureProps.Props.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Independence.Integration

/-! # Hölder's inequality over residue classes for a separated family

The product bound (e.b.product) of `sections/10-bounded.tex:136-139`, for a family indexed by `ℤ`
whose subfamilies with gaps at least `r` are independent. Weights in `(0, 1]` are taken out by
Jensen's inequality, so that the boundary factors need no separate estimate. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace QuenchedIntermittency

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Hölder over the residues modulo `r`, then independence inside each residue. -/
theorem lintegral_prod_le_of_separated {r : ℕ} (hr : 0 < r) {X : ℤ → Ω → ℝ≥0∞}
    (hX : ∀ i, Measurable (X i))
    (hind : ∀ S : Finset ℤ, (∀ i ∈ S, ∀ j ∈ S, i < j → (r : ℤ) ≤ j - i) →
      iIndepFun (fun i : S ↦ X i) μ) (S : Finset ℤ) :
    ∫⁻ ω, ∏ i ∈ S, X i ω ∂μ ≤ ∏ i ∈ S, (∫⁻ ω, X i ω ^ (r : ℝ) ∂μ) ^ (r : ℝ)⁻¹ := by
  classical
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hrz : (0 : ℤ) < r := by exact_mod_cast hr
  let R := Finset.Ico (0 : ℤ) r
  let part (b : ℤ) := {i ∈ S | i % r = b}
  have hpart (G : ℤ → ℝ≥0∞) : ∏ b ∈ R, ∏ i ∈ part b, G i = ∏ i ∈ S, G i :=
    Finset.prod_fiberwise_of_maps_to
      (fun i _ ↦ Finset.mem_Ico.2 ⟨Int.emod_nonneg i hrz.ne', Int.emod_lt_of_pos i hrz⟩) G
  have hclass (b : ℤ) : ∫⁻ ω, ∏ i ∈ part b, X i ω ^ (r : ℝ) ∂μ =
      ∏ i ∈ part b, ∫⁻ ω, X i ω ^ (r : ℝ) ∂μ := by
    have hsep : ∀ i ∈ part b, ∀ j ∈ part b, i < j → (r : ℤ) ≤ j - i := fun i hi j hj hij ↦
      Int.le_of_dvd (by omega) (Int.ModEq.dvd
        ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm))
    have h := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _
      ((hind _ hsep).comp (fun _ x ↦ x ^ (r : ℝ)) fun _ ↦ by fun_prop)
      fun i ↦ (hX i).pow_const _
    have hc (G : ℤ → ℝ≥0∞) : ∏ i : part b, G i = ∏ i ∈ part b, G i := Finset.prod_coe_sort _ _
    exact (lintegral_congr fun ω ↦ (hc fun i ↦ X i ω ^ (r : ℝ)).symm).trans
      (h.trans (hc fun i ↦ ∫⁻ ω, X i ω ^ (r : ℝ) ∂μ))
  calc
    _ = ∫⁻ ω, ∏ b ∈ R, (∏ i ∈ part b, X i ω ^ (r : ℝ)) ^ (r : ℝ)⁻¹ ∂μ := by
      refine lintegral_congr fun ω ↦ ?_
      simp_rw [← ENNReal.prod_rpow_of_nonneg (inv_nonneg.2 hr'.le), ENNReal.rpow_rpow_inv hr'.ne']
      exact (hpart fun i ↦ X i ω).symm
    _ ≤ ∏ b ∈ R, (∫⁻ ω, ∏ i ∈ part b, X i ω ^ (r : ℝ) ∂μ) ^ (r : ℝ)⁻¹ :=
      ENNReal.lintegral_prod_norm_pow_le R
        (fun b _ ↦ (Finset.measurable_fun_prod _ fun i _ ↦ (hX i).pow_const _).aemeasurable)
        (by simp [R, hr'.ne']) fun _ _ ↦ inv_nonneg.2 hr'.le
    _ = _ := by
      simp_rw [hclass, ← ENNReal.prod_rpow_of_nonneg (inv_nonneg.2 hr'.le)]
      exact hpart _

/-- (e.b.product) with weights: if `E e^{r Y_i} ≤ e^D` for all `i` and `0 < θ_i ≤ 1`, then
`E exp(∑ θ_i Y_i) ≤ exp((D/r) ∑ θ_i)`. -/
theorem lintegral_exp_weighted_sum_le [IsProbabilityMeasure μ] {r : ℕ} (hr : 0 < r)
    {Y : ℤ → Ω → ℝ} (hY : ∀ i, Measurable (Y i))
    (hind : ∀ S : Finset ℤ, (∀ i ∈ S, ∀ j ∈ S, i < j → (r : ℤ) ≤ j - i) →
      iIndepFun (fun i : S ↦ Y i) μ) {D : ℝ}
    (hD : ∀ i, ∫⁻ ω, ENNReal.ofReal (Real.exp (r * Y i ω)) ∂μ ≤ ENNReal.ofReal (Real.exp D))
    {θ : ℤ → ℝ} (hθ : ∀ i, 0 < θ i ∧ θ i ≤ 1) (S : Finset ℤ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i ∈ S, θ i * Y i ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp (D / r * ∑ i ∈ S, θ i)) := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hpow (x s : ℝ) : ENNReal.ofReal (Real.exp x) ^ s = ENNReal.ofReal (Real.exp (x * s)) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), Real.exp_mul]
  have hprod (g : ℤ → ℝ) : ENNReal.ofReal (Real.exp (∑ i ∈ S, g i)) =
      ∏ i ∈ S, ENNReal.ofReal (Real.exp (g i)) := by
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  simp_rw [Finset.mul_sum, hprod]
  refine (lintegral_prod_le_of_separated hr
    (X := fun i ω ↦ ENNReal.ofReal (Real.exp (θ i * Y i ω))) (fun i ↦ by have := hY i; fun_prop)
    (fun T hT ↦ (hind T hT).comp (fun i y ↦ ENNReal.ofReal (Real.exp (θ i * y)))
      fun i ↦ by fun_prop) S).trans (Finset.prod_le_prod fun i _ ↦ ?_)
  have hJ := IntermittentField.ivprop_lintegral_rpow_le (P := μ)
    (f := fun ω ↦ ENNReal.ofReal (Real.exp (r * Y i ω)))
    (by have := hY i; fun_prop) (hθ i).1 (hθ i).2
  simp_rw [hpow] at hJ ⊢
  calc
    _ = (∫⁻ ω, ENNReal.ofReal (Real.exp (r * Y i ω * θ i)) ∂μ) ^ (r : ℝ)⁻¹ := by
      congr 1
      exact lintegral_congr fun ω ↦ by congr 2; ring
    _ ≤ ((ENNReal.ofReal (Real.exp D)) ^ θ i) ^ (r : ℝ)⁻¹ := by
      gcongr
      · exact hJ.trans (ENNReal.rpow_le_rpow (hD i) (hθ i).1.le)
    _ = _ := by rw [hpow, hpow]; congr 2; ring

end QuenchedIntermittency
