module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fin.VecNotation

/-!
# The moment estimate after conditioning

Step 4 of Proposition 5.4(b). Hölder assigns reciprocal exponent `1/20` to each window weight, `1/10` to each error
and `7/10` to the oscillation; at the wide orders of the order theorems (`sections/12-order.tex`, Step 8.1)
the reciprocal exponents are `1/(2R)`, `1/(2R)` and `1 - 2/R`. In the one-window case the constant function one takes up
the remaining reciprocal exponent.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace QuenchedIntermittency.Moments

/-- The Hölder estimate on the resampling space with free exponents: the reciprocal exponent is `α` for
the product of the window weights, `β` for each of the two errors and `r₀` for the oscillation. -/
theorem qiwin_holder_of_exponents {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hr : Fintype.card ι ≤ 2) {s α β r₀ : ℝ} (hs : 0 ≤ s) (hα : 0 < α)
    (hβ : 0 < β) (hr₀ : 0 < r₀) (hsum : r₀ + (α + (β + β)) = 1)
    {G : ι → Ω → ℝ≥0∞} {Z Z' O : Ω → ℝ≥0∞} (hG : ∀ a, AEMeasurable (G a) μ)
    (hZ : AEMeasurable Z μ) (hZ' : AEMeasurable Z' μ) (hO : AEMeasurable O μ)
    {B : ℝ≥0∞} (hgm : ∀ a, ∫⁻ ω, G a ω ^ (2 / α) ∂μ ≤ (3 : ℝ≥0∞) ^ (2 / α))
    (hzm : ∫⁻ ω, Z ω ^ (2 * s / β) ∂μ ≤ B ^ (2 * s / β))
    (hzm' : ∫⁻ ω, Z' ω ^ (2 * s / β) ∂μ ≤ B ^ (2 * s / β)) :
    (∫⁻ ω, (∏ a, G a ω) * (Z ω * Z' ω) ^ (2 * s) * O ω ^ s ∂μ) ≤
      (3 : ℝ≥0∞) ^ Fintype.card ι * B ^ (4 * s) * (∫⁻ ω, O ω ^ (s / r₀) ∂μ) ^ r₀ := by
  let f : Option ι → Ω → ℝ≥0∞ := fun a ↦
    a.elim (fun _ ↦ 1) (fun a ω ↦ G a ω ^ (2 / α))
  let t : Option ι → ℝ := fun a ↦ a.elim (1 - (Fintype.card ι : ℝ) / 2) (fun _ ↦ 1 / 2)
  have ht0 : ∀ a, 0 ≤ t a := by
    intro a
    cases a with
    | none =>
      have : (Fintype.card ι : ℝ) ≤ 2 := by exact_mod_cast hr
      dsimp [t]
      linarith
    | some a => norm_num [t]
  have hts : ∑ a, t a = 1 := by
    simp [Fintype.sum_option, t, div_eq_mul_inv]
  have hf : ∀ a, AEMeasurable (f a) μ := by
    intro a
    cases a with
    | none => exact aemeasurable_const
    | some a => exact (hG a).pow_const _
  have hgl := ENNReal.lintegral_prod_norm_pow_le (μ := μ) Finset.univ
    (fun a _ ↦ hf a) hts (fun a _ ↦ ht0 a)
  have hα' : 0 ≤ 1 / α := by positivity
  have hhalf : 2 / α * (1 / 2) = 1 / α := by ring
  have hGprod : ∫⁻ ω, (∏ a, G a ω) ^ (1 / α) ∂μ ≤ ((3 : ℝ≥0∞) ^ Fintype.card ι) ^ (1 / α) := by
    have hGm : ∀ a, (∫⁻ ω, G a ω ^ (2 / α) ∂μ) ^ (1 / 2 : ℝ) ≤ (3 : ℝ≥0∞) ^ (1 / α) := fun a ↦
      (ENNReal.rpow_le_rpow (hgm a) (by norm_num)).trans_eq (by rw [← ENNReal.rpow_mul, hhalf])
    simp only [Fintype.prod_option, f, t, Option.elim, ENNReal.one_rpow, one_mul, lintegral_const,
      measure_univ, ENNReal.one_rpow, mul_one] at hgl
    simp_rw [← ENNReal.rpow_mul, hhalf] at hgl
    simp_rw [← ENNReal.prod_rpow_of_nonneg hα']
    refine hgl.trans ?_
    rw [← show (∏ _ : ι, (3 : ℝ≥0∞)) = 3 ^ Fintype.card ι by simp, ← ENNReal.prod_rpow_of_nonneg hα']
    exact Finset.prod_le_prod fun a _ ↦ hGm a
  let F : Fin 3 → Ω → ℝ≥0∞ := ![fun ω ↦ (∏ a, G a ω) ^ (1 / α),
    fun ω ↦ Z ω ^ (2 * s / β), fun ω ↦ Z' ω ^ (2 * s / β)]
  let v : Fin 3 → ℝ := ![α, β, β]
  have hF : ∀ i, AEMeasurable (F i) μ := by
    intro i
    fin_cases i
    · exact (Finset.univ.aemeasurable_fun_prod fun a _ ↦ hG a).pow_const _
    · exact hZ.pow_const _
    · exact hZ'.pow_const _
  have hh := ENNReal.lintegral_mul_prod_norm_pow_le (μ := μ) Finset.univ
    (hO.pow_const (s / r₀)) (fun i _ ↦ hF i) r₀ (p := v)
    (by simpa [Fin.sum_univ_succ, v] using hsum) hr₀.le
    (by intro i _; fin_cases i <;> simp [v, hα.le, hβ.le])
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, F, v, Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one] at hh
  have he : 2 * s / β * β = 2 * s := div_mul_cancel₀ _ hβ.ne'
  have ho : s / r₀ * r₀ = s := div_mul_cancel₀ _ hr₀.ne'
  have ha : 1 / α * α = 1 := div_mul_cancel₀ _ hα.ne'
  simp_rw [← ENNReal.rpow_mul, he, ho, ha, ENNReal.rpow_one] at hh
  have hleft := lintegral_congr (μ := μ) (fun ω ↦ show
    O ω ^ s * ((∏ a, G a ω) * (Z ω ^ (2 * s) * Z' ω ^ (2 * s))) =
    (∏ a, G a ω) * (Z ω * Z' ω) ^ (2 * s) * O ω ^ s by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]; ac_rfl)
  rw [← hleft]
  refine hh.trans ?_
  have hprod := ENNReal.rpow_le_rpow hGprod hα.le
  rw [← ENNReal.rpow_mul, ha, ENNReal.rpow_one] at hprod
  have hz := ENNReal.rpow_le_rpow hzm hβ.le
  have hz' := ENNReal.rpow_le_rpow hzm' hβ.le
  rw [← ENNReal.rpow_mul, he] at hz hz'
  calc
    _ ≤ (∫⁻ ω, O ω ^ (s / r₀) ∂μ) ^ r₀ *
        ((3 : ℝ≥0∞) ^ Fintype.card ι * (B ^ (2 * s) * B ^ (2 * s))) :=
      mul_le_mul' le_rfl (mul_le_mul' hprod (mul_le_mul' hz hz'))
    _ = _ := by
      rw [← ENNReal.rpow_add_of_nonneg (2 * s) (2 * s) (by positivity) (by positivity),
        show 2 * s + 2 * s = 4 * s by ring]
      ac_rfl

/-- The exponents of Step 4 for `α = β = 1/10` and `r₀ = 7/10`. -/
theorem qiwin_tenth_exponents (s : ℝ) :
    (2 : ℝ) / (1 / 10) = (20 : ℕ) ∧ 2 * s / (1 / 10) = 20 * s ∧ s / (7 / 10) = 10 / 7 * s :=
  ⟨by norm_num, by ring, by ring⟩

/-- The Hölder estimate on the resampling space, given the twentieth moments
of the window weights and the order-`20rp` moments of the two errors. -/
theorem qiwinB5_holder {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hr : Fintype.card ι ≤ 2) {s : ℝ} (hs : 0 ≤ s)
    {G : ι → Ω → ℝ≥0∞} {Z Z' O : Ω → ℝ≥0∞} (hG : ∀ a, AEMeasurable (G a) μ)
    (hZ : AEMeasurable Z μ) (hZ' : AEMeasurable Z' μ) (hO : AEMeasurable O μ)
    {B : ℝ≥0∞} (hgm : ∀ a, ∫⁻ ω, G a ω ^ (20 : ℕ) ∂μ ≤ (3 : ℝ≥0∞) ^ (20 : ℕ))
    (hzm : ∫⁻ ω, Z ω ^ (20 * s) ∂μ ≤ B ^ (20 * s))
    (hzm' : ∫⁻ ω, Z' ω ^ (20 * s) ∂μ ≤ B ^ (20 * s)) :
    (∫⁻ ω, (∏ a, G a ω) * (Z ω * Z' ω) ^ (2 * s) * O ω ^ s ∂μ) ≤
      (3 : ℝ≥0∞) ^ Fintype.card ι * B ^ (4 * s) *
        (∫⁻ ω, O ω ^ (10 / 7 * s) ∂μ) ^ (7 / 10 : ℝ) := by
  obtain ⟨h₂, h₂₀, h₇⟩ := qiwin_tenth_exponents s
  rw [← h₂₀] at hzm hzm'
  rw [← h₇]
  exact qiwin_holder_of_exponents (α := 1 / 10) hr hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hG hZ hZ' hO
    (by simpa only [h₂, ENNReal.rpow_natCast] using hgm) hzm hzm'

end QuenchedIntermittency.Moments
