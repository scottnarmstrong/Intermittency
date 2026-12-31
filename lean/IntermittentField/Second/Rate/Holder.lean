module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Norm calculus for the moments of Step 3

`sections/10-second.tex:54`: "Hölder's inequality ... with the exponent `3q` for each of `Θ²`, `ℰ` and
`(1+ℰ)⁵`". For nonnegative real functions `f`, `‖f‖_{L^p} = (∫⁻ ofReal(f)^p)^{1/p}`; this gives Hölder for
three factors (`sorate_holder3`) and the rule for powers (`sorate_eLpNorm_pow`).
-/

public section

namespace IntermittentField

open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- `‖f‖_{L^p}` of a nonnegative function in terms of the lower integral. -/
theorem sorate_eLpNorm_eq {f : Ω → ℝ} (hm : Measurable f) (hf : ∀ ω, 0 ≤ f ω) {p : ℝ}
    (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) μ = (∫⁻ ω, ENNReal.ofReal (f ω) ^ p ∂μ) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  simp only [Real.enorm_eq_ofReal (hf _)]

/-- Hölder for three nonnegative measurable functions with exponent `3q` each. -/
theorem sorate_holder3 {X Y Z : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hZ : Measurable Z) (h0X : ∀ ω, 0 ≤ X ω) (h0Y : ∀ ω, 0 ≤ Y ω) (h0Z : ∀ ω, 0 ≤ Z ω) {q : ℝ}
    (hq : 0 < q) :
    eLpNorm (fun ω ↦ X ω * Y ω * Z ω) (ENNReal.ofReal q) μ ≤
      eLpNorm X (ENNReal.ofReal (3 * q)) μ * eLpNorm Y (ENNReal.ofReal (3 * q)) μ *
        eLpNorm Z (ENNReal.ofReal (3 * q)) μ := by
  have h3q : 0 < 3 * q := by positivity
  rw [sorate_eLpNorm_eq (show Measurable fun ω ↦ X ω * Y ω * Z ω from (hX.mul hY).mul hZ) (fun ω ↦ mul_nonneg (mul_nonneg (h0X ω) (h0Y ω)) (h0Z ω)) hq,
    sorate_eLpNorm_eq hX h0X h3q, sorate_eLpNorm_eq hY h0Y h3q, sorate_eLpNorm_eq hZ h0Z h3q]
  set F : Fin 3 → Ω → ℝ≥0∞ := ![fun ω ↦ ENNReal.ofReal (X ω) ^ (3 * q),
    fun ω ↦ ENNReal.ofReal (Y ω) ^ (3 * q), fun ω ↦ ENNReal.ofReal (Z ω) ^ (3 * q)] with hF
  have key := ENNReal.lintegral_prod_norm_pow_le (μ := μ) Finset.univ (f := F)
    (fun i _ ↦ by
      fin_cases i
      · exact (ENNReal.measurable_ofReal.comp hX).pow_const _ |>.aemeasurable
      · exact (ENNReal.measurable_ofReal.comp hY).pow_const _ |>.aemeasurable
      · exact (ENNReal.measurable_ofReal.comp hZ).pow_const _ |>.aemeasurable)
    (p := fun _ ↦ (1 / 3 : ℝ)) (by simp [Finset.sum_const]) (fun _ _ ↦ by norm_num)
  simp only [Fin.prod_univ_three] at key
  have key' : ∫⁻ ω, (ENNReal.ofReal (X ω) ^ (3 * q)) ^ (1 / 3 : ℝ) *
      (ENNReal.ofReal (Y ω) ^ (3 * q)) ^ (1 / 3 : ℝ) * (ENNReal.ofReal (Z ω) ^ (3 * q)) ^ (1 / 3 : ℝ) ∂μ ≤
      (∫⁻ ω, ENNReal.ofReal (X ω) ^ (3 * q) ∂μ) ^ (1 / 3 : ℝ) *
      (∫⁻ ω, ENNReal.ofReal (Y ω) ^ (3 * q) ∂μ) ^ (1 / 3 : ℝ) *
      (∫⁻ ω, ENNReal.ofReal (Z ω) ^ (3 * q) ∂μ) ^ (1 / 3 : ℝ) := key
  have hpt : ∀ (a : ℝ≥0∞), (a ^ (3 * q)) ^ (1 / 3 : ℝ) = a ^ q := fun a ↦ by
    rw [← ENNReal.rpow_mul]; congr 1; ring
  simp only [hpt] at key'
  have e1 : ∀ ω, ENNReal.ofReal (X ω * Y ω * Z ω) ^ q = ENNReal.ofReal (X ω) ^ q *
      ENNReal.ofReal (Y ω) ^ q * ENNReal.ofReal (Z ω) ^ q := fun ω ↦ by
    rw [ENNReal.ofReal_mul (mul_nonneg (h0X ω) (h0Y ω)), ENNReal.ofReal_mul (h0X ω),
      ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  simp only [e1]
  refine (ENNReal.rpow_le_rpow key' (by positivity : (0 : ℝ) ≤ 1 / q)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  refine le_of_eq (congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_) <;> congr 1 <;> field_simp

/-- `‖f^a‖_{L^p} = ‖f‖_{L^{ap}}^a` for `f ≥ 0`. -/
private theorem sorate_eLpNorm_pow {f : Ω → ℝ} (hm : Measurable f) (hf : ∀ ω, 0 ≤ f ω) {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    eLpNorm (fun ω ↦ f ω ^ a) (ENNReal.ofReal p) μ = eLpNorm f (ENNReal.ofReal (a * p)) μ ^ a := by
  have hap : 0 < a * p := by positivity
  rw [sorate_eLpNorm_eq (hm.pow_const a) (fun ω ↦ Real.rpow_nonneg (hf ω) a) hp,
    sorate_eLpNorm_eq hm hf hap, ← ENNReal.rpow_mul]
  have : ∀ ω, ENNReal.ofReal (f ω ^ a) ^ p = ENNReal.ofReal (f ω) ^ (a * p) := fun ω ↦ by
    rw [← ENNReal.ofReal_rpow_of_nonneg (hf ω) ha.le, ← ENNReal.rpow_mul]
  simp only [this]
  congr 1
  field_simp

/-- `‖f^n‖_{L^p} = ‖f‖_{L^{np}}^n` for `f ≥ 0` and `n ≥ 1`. -/
private theorem sorate_eLpNorm_npow {f : Ω → ℝ} (hm : Measurable f) (hf : ∀ ω, 0 ≤ f ω) {n : ℕ} (hn : 0 < n)
    {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun ω ↦ f ω ^ n) (ENNReal.ofReal p) μ = eLpNorm f (ENNReal.ofReal (n * p)) μ ^ n := by
  have := sorate_eLpNorm_pow (μ := μ) hm hf (a := (n : ℝ)) (by exact_mod_cast hn) hp
  simpa only [Real.rpow_natCast, ENNReal.rpow_natCast] using this

/-- **The Hölder step of Step 3** (`10:54`): on a probability space, with `‖Θ‖_{6q} ≤ a`, `‖ℰ‖_{3q} ≤ b` and
`‖ℰ‖_{15q} ≤ b'`, `‖c Θ² ℰ(1+ℰ)⁵‖_q ≤ c a² b (1+b')⁵`. -/
theorem sorate_assembly [IsProbabilityMeasure μ] {E Θ : Ω → ℝ} (hEm : Measurable E) (hΘm : Measurable Θ)
    (hE0 : ∀ ω, 0 ≤ E ω) (hΘ0 : ∀ ω, 0 ≤ Θ ω) {q c a b b' : ℝ} (hq : 1 ≤ q) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hb' : 0 ≤ b') (hΘ : eLpNorm Θ (ENNReal.ofReal (6 * q)) μ ≤ ENNReal.ofReal a)
    (hE3 : eLpNorm E (ENNReal.ofReal (3 * q)) μ ≤ ENNReal.ofReal b)
    (hE15 : eLpNorm E (ENNReal.ofReal (15 * q)) μ ≤ ENNReal.ofReal b') :
    eLpNorm (fun ω ↦ c * (Θ ω ^ 2 * (E ω * (1 + E ω) ^ 5))) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (c * a ^ 2 * b * (1 + b') ^ 5) := by
  have hq0 : 0 < q := by linarith
  have hXm : Measurable fun ω ↦ c * Θ ω ^ 2 := (hΘm.pow_const 2).const_mul _
  have h1Em : Measurable fun ω ↦ 1 + E ω := measurable_const.add hEm
  have h1E : ∀ ω, 0 ≤ 1 + E ω := fun ω ↦ by linarith [hE0 ω]
  have hX : eLpNorm (fun ω ↦ c * Θ ω ^ 2) (ENNReal.ofReal (3 * q)) μ ≤ ENNReal.ofReal (c * a ^ 2) := by
    have h1 : (fun ω ↦ c * Θ ω ^ 2) = c • fun ω ↦ Θ ω ^ 2 := rfl
    have h6 : ((2 : ℕ) : ℝ) * (3 * q) = 6 * q := by push_cast; ring
    rw [h1, eLpNorm_const_smul, Real.enorm_eq_ofReal hc,
      sorate_eLpNorm_npow (μ := μ) hΘm hΘ0 two_pos (by positivity), h6, ENNReal.ofReal_mul hc,
      ENNReal.ofReal_pow ha]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hΘ 2)
  have hZ : eLpNorm (fun ω ↦ (1 + E ω) ^ 5) (ENNReal.ofReal (3 * q)) μ ≤ ENNReal.ofReal ((1 + b') ^ 5) := by
    have h15 : ((5 : ℕ) : ℝ) * (3 * q) = 15 * q := by push_cast; ring
    have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (15 * q) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have h1E' : eLpNorm (fun ω ↦ 1 + E ω) (ENNReal.ofReal (15 * q)) μ ≤ ENNReal.ofReal (1 + b') := by
      refine (eLpNorm_add_le (f := fun _ : Ω ↦ (1 : ℝ)) (g := E) hp1).trans ?_
      rw [ENNReal.ofReal_add zero_le_one hb', ENNReal.ofReal_one]
      refine add_le_add (le_of_eq ?_) hE15
      rw [eLpNorm_const _ (zero_lt_one.trans_le hp1).ne' (IsProbabilityMeasure.ne_zero μ)]
      simp
    rw [sorate_eLpNorm_npow (μ := μ) h1Em h1E (by norm_num) (by positivity), h15,
      ENNReal.ofReal_pow (by positivity)]
    exact pow_le_pow_left' h1E' 5
  have h : (fun ω ↦ c * (Θ ω ^ 2 * (E ω * (1 + E ω) ^ 5))) =
      fun ω ↦ c * Θ ω ^ 2 * E ω * (1 + E ω) ^ 5 := funext fun ω ↦ by ring
  rw [h]
  refine (sorate_holder3 hXm hEm (h1Em.pow_const 5) (fun ω ↦ mul_nonneg hc (sq_nonneg _)) hE0
    (fun ω ↦ pow_nonneg (h1E ω) _) hq0).trans ?_
  have h0 : 0 ≤ c * a ^ 2 := mul_nonneg hc (sq_nonneg _)
  rw [ENNReal.ofReal_mul (mul_nonneg h0 hb), ENNReal.ofReal_mul h0]
  exact mul_le_mul' (mul_le_mul' hX hE3) hZ

end IntermittentField
