module

public import AnomalousScaling.Common.SubGaussian.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import AnomalousScaling.Common.Range.Arithmetic

/-! # The exceptional event for the localized Taylor estimate

A union of two fresh-block tails has exponentially small probability. An
independent base observation retains that small factor after restriction.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace AnomalousScaling.Step

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

private theorem step_measure_norm_gt {E : Type*} [NormedAddCommGroup E]
    {X : Ω → E} (hX : AEMeasurable (fun ω ↦ ‖X ω‖) μ)
    {b t : ℝ} (ht : 0 ≤ t)
    (hψ : SubGaussian.psi2Norm X μ < ENNReal.ofReal b) :
    μ {ω | t < ‖X ω‖} ≤ ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / b ^ 2))) := by
  let f (ω : Ω) := ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / b ^ 2))
  let a := Real.exp (t ^ 2 / b ^ 2)
  have ha : 0 < a := Real.exp_pos _
  have hf : AEMeasurable f μ :=
    (Real.continuous_exp.measurable.comp_aemeasurable ((hX.pow_const (2 : ℕ)).div_const _)).ennreal_ofReal
  have hsub : {ω | t < ‖X ω‖} ⊆ {ω | ENNReal.ofReal a ≤ f ω} := by
    intro ω hω
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht hω.le 2) (sq_nonneg _)))
  calc
    _ ≤ (∫⁻ ω, f ω ∂μ) / ENNReal.ofReal a :=
      (measure_mono hsub).trans (meas_ge_le_lintegral_div hf
        (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top)
    _ ≤ 2 / ENNReal.ofReal a := by
      gcongr
      exact SubGaussian.lintegral_exp_sq_le_two_of_lt hψ
    _ = _ := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_div_of_pos ha, div_eq_mul_inv, Real.exp_neg]

/-- A fixed tolerance on each of the two fresh factors gives a Gaussian bound
for any exceptional set covered by their failures. -/
theorem step_exceptional_measure_of_fresh_factors {E : Type*} [NormedAddCommGroup E]
    {X Y : Ω → E} (hX : AEMeasurable (fun ω ↦ ‖X ω‖) μ)
    (hY : AEMeasurable (fun ω ↦ ‖Y ω‖) μ) {K γ h t : ℝ}
    (hK : 0 < K) (hγ : 0 < γ) (hh : 0 < h) (ht : 0 < t)
    (hψX : SubGaussian.psi2Norm X μ ≤ ENNReal.ofReal (K * Real.sqrt (γ * h)))
    (hψY : SubGaussian.psi2Norm Y μ ≤ ENNReal.ofReal (K * Real.sqrt (γ * h)))
    {B : Set Ω} (hB : B ⊆ {ω | t < ‖X ω‖} ∪ {ω | t < ‖Y ω‖}) :
    μ B ≤ ENNReal.ofReal (4 * Real.exp (-(t ^ 2 / (4 * K ^ 2)) / (γ * h))) := by
  let b := K * Real.sqrt (γ * h)
  have hb : 0 < b := mul_pos hK (Real.sqrt_pos.mpr (mul_pos hγ hh))
  have hb₂ : 0 < 2 * b := by positivity
  have hlt : ENNReal.ofReal b < ENNReal.ofReal (2 * b) :=
    (ENNReal.ofReal_lt_ofReal_iff hb₂).2 (by linarith)
  have hx := step_measure_norm_gt hX ht.le (hψX.trans_lt hlt)
  have hy := step_measure_norm_gt hY ht.le (hψY.trans_lt hlt)
  have hex : -(t ^ 2 / (2 * b) ^ 2) = -(t ^ 2 / (4 * K ^ 2)) / (γ * h) := by
    dsimp only [b]
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos hγ hh).le]
    ring
  refine (measure_mono hB).trans ((measure_union_le _ _).trans ((add_le_add hx hy).trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), hex]
  congr 1
  ring

/-- On the logarithmic block scale, the Gaussian tail pays a full power of
the intensity for each order between one and two. -/
theorem step_exp_block_tail_le_rpow {κ γ a p : ℝ} {h : ℕ}
    (hκ : 2 / 3 < κ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hh : 0 < h)
    (hblock : (h : ℤ) = ⌈κ * |Real.logb 3 γ|⌉)
    (hp₂ : p ≤ 2) (ha : 4 * γ * (h : ℝ) ^ 2 ≤ a) :
    Real.exp (-a / (γ * h)) ≤ γ ^ p := by
  have hh₀ : (0 : ℝ) < h := by exact_mod_cast hh
  have hlog := (AnomalousScaling.Range.abs_log_le_inv_mul_block_length hγ hγ₁ hκ hblock)
  have hlog' := hlog.1.trans hlog.2
  rw [abs_of_nonpos (Real.log_nonpos hγ.le hγ₁)] at hlog'
  rw [Real.rpow_def_of_pos hγ, Real.exp_le_exp]
  have hquad : (4 : ℝ) * h ≤ a / (γ * h) := by
    apply (le_div_iff₀ (mul_pos hγ hh₀)).2
    convert ha using 1
    ring
  have hs : p * (-Real.log γ) ≤ 2 * (2 * h) :=
    mul_le_mul hp₂ hlog' (neg_nonneg.mpr (Real.log_nonpos hγ.le hγ₁)) (by norm_num)
  rw [mul_neg] at hs
  rw [mul_comm (Real.log γ), neg_div]
  rw [show 2 * (2 * (h : ℝ)) = 4 * (h : ℝ) by ring] at hs
  exact neg_le.mp (hs.trans hquad)

/-- Restricting an independent integrable base weight costs exactly the
probability of the exceptional event. -/
theorem step_setIntegral_eq_mul_of_indep {G H : MeasurableSpace Ω}
    (hG : G ≤ mΩ) (hH : H ≤ mΩ)
    (hind : Indep G H μ) {B : Set Ω} (hB : MeasurableSet[G] B)
    {f : Ω → ℝ} (hf : Measurable[H] f) :
    (∫ ω in B, f ω ∂μ) = μ.real B * ∫ ω, f ω ∂μ := by
  let J := B.indicator (fun _ : Ω ↦ (1 : ℝ))
  have hJ : Measurable[G] J := measurable_const.indicator hB
  have hi : J ⟂ᵢ[μ] f := indep_of_indep_of_le hind hJ.comap_le hf.comap_le
  have he (ω : Ω) : J ω * f ω = B.indicator f ω := by
    by_cases hw : ω ∈ B <;> simp [J, hw]
  have hJm : Measurable[mΩ] J := hJ.mono hG le_rfl
  have hfm : Measurable[mΩ] f := hf.mono hH le_rfl
  have hh := hi.integral_fun_mul_eq_mul_integral hJm.aestronglyMeasurable hfm.aestronglyMeasurable
  simpa only [he, J, integral_indicator (hG _ hB), setIntegral_const, smul_eq_mul, mul_one]
    using hh

end AnomalousScaling.Step
