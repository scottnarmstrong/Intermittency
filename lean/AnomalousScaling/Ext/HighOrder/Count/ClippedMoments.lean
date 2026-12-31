module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import AnomalousScaling.Prelim.Count.ExcessMoment
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Single-column exponential bounds for *Quenched intermittency*, Step 5f(e) -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace AnomalousScaling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem clipped_exp_chord {v x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    Real.exp (x * v) ≤ (1 - x) + x * Real.exp v := by
  simpa only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] using
    (convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ v)
      (sub_nonneg.mpr hx₁) hx (sub_add_cancel (1 : ℝ) x))

/-- The linear charge on a nonnegative column with a sub-exponential or sub-Gaussian moment. -/
theorem clipped_bulk_moment {j : ℕ} {u : Ω → ℝ} (hu : Measurable u)
    {x : ℝ} (hx : 0 ≤ x) (hj : j = 2 ∨ j = 1 ∧ x ≤ 1)
    (hm : (∫⁻ ω, ENNReal.ofReal (Real.exp (u ω ^ j)) ∂μ) ≤ 2) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (x * u ω)) ∂μ) ≤
      ENNReal.ofReal (Real.exp (6 * (x + if j = 2 then x ^ 2 else 0))) := by
  have hlin : (∫⁻ ω, ENNReal.ofReal (Real.exp (u ω)) ∂μ) ≤ ENNReal.ofReal 6 := by
    rcases hj with rfl | ⟨rfl, _⟩
    · calc
        _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp 1 * Real.exp (u ω ^ 2)) ∂μ := by
          refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg (u ω - 1)])
        _ ≤ _ := by
          simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
          rw [lintegral_const_mul _ (by fun_prop)]
          refine (mul_le_mul_right hm _).trans ?_
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          exact ENNReal.ofReal_le_ofReal (by linarith only [Real.exp_one_lt_three])
    · simpa only [pow_one] using hm.trans (by norm_num)
  by_cases hx₁ : x ≤ 1
  · have he : 1 + 6 * x ≤ Real.exp (6 * x) := by simpa only [add_comm] using Real.add_one_le_exp (6 * x)
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (1 - x) + ENNReal.ofReal x *
          ENNReal.ofReal (Real.exp (u ω)) ∂μ := by
        refine lintegral_mono fun ω ↦ ?_
        rw [← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_add (sub_nonneg.mpr hx₁) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (clipped_exp_chord hx hx₁)
      _ ≤ ENNReal.ofReal (1 + 6 * x) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ (by fun_prop)]
        refine (add_le_add_right (mul_le_mul_right hlin _) _).trans ?_
        rw [← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_add (sub_nonneg.mpr hx₁) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith only [hx])
      _ ≤ _ := ENNReal.ofReal_le_ofReal (he.trans
        (Real.exp_le_exp.mpr (by split_ifs <;> nlinarith only [sq_nonneg x])))
  · have hj₂ : j = 2 := hj.resolve_right (fun h ↦ hx₁ h.2)
    subst j
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (x ^ 2) * Real.exp (u ω ^ 2)) ∂μ := by
        refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg (x - u ω), sq_nonneg x, sq_nonneg (u ω)])
      _ ≤ ENNReal.ofReal (Real.exp (x ^ 2) * 2) := by
        simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
        rw [lintegral_const_mul _ (by fun_prop), ENNReal.ofReal_ofNat]
        exact mul_le_mul_right hm _
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hex : 2 ≤ Real.exp x := by linarith only [Real.add_one_le_exp x, lt_of_not_ge hx₁]
        refine (mul_le_mul_of_nonneg_left hex (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by simp only [ite_true]; nlinarith only [hx, sq_nonneg x])

/-- An exponential tail for the normalized power of the rare part controls the charge
on its smaller power. -/
theorem clipped_rare_moment {β δ C₁ c₁ γ q : ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    (hδβ : δ ≤ β) (hC₁ : 0 ≤ C₁) (hq : 0 ≤ q)
    (hq₁ : q * Real.exp (-(c₁ * δ) / γ) ≤ 1 / 2)
    {V : Ω → ℝ} (hm : Measurable V) (hV : ∀ ω, 0 ≤ V ω)
    (htail : ∀ z : ℝ, 0 ≤ z → μ {ω | z < V ω} ≤
      ENNReal.ofReal (C₁ * Real.exp (-((z * Real.exp (c₁ / γ)) ^ β)))) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (q * V ω ^ δ)) ∂μ) ≤
      ENNReal.ofReal (Real.exp ((1 + 2 * C₁) * q * Real.exp (-(c₁ * δ) / γ))) := by
  let A := Real.exp (c₁ / γ)
  let W (ω : Ω) := (V ω * A) ^ β
  let decay := Real.exp (-(c₁ * δ) / γ)
  let p := q * decay
  have hA : 0 < A := Real.exp_pos _
  have hW (ω : Ω) : 0 ≤ W ω := Real.rpow_nonneg (mul_nonneg (hV ω) hA.le) _
  have hWm : Measurable W := (hm.mul_const A).pow_const β
  have hp : 0 ≤ p := by dsimp [p, decay]; positivity
  have htail' (z : ℝ) (hz : 0 ≤ z) : μ {ω | ENNReal.ofReal z < ENNReal.ofReal (W ω)} ≤
      ENNReal.ofReal (C₁ * Real.exp (-z / 1)) := by
    let x := z ^ β⁻¹
    have hx : 0 ≤ x := Real.rpow_nonneg hz _
    have hex : x ^ β = z := by
      dsimp only [x]
      rw [← Real.rpow_mul hz, inv_mul_cancel₀ hβ.ne', Real.rpow_one]
    rw [div_one]
    refine (measure_mono (t := {ω | x / A < V ω}) fun ω hω ↦ ?_).trans ?_
    · apply (div_lt_iff₀ hA).2
      have hh := (ENNReal.ofReal_lt_ofReal_iff'.1 hω).1
      rw [← hex] at hh
      exact (Real.rpow_lt_rpow_iff hx (mul_nonneg (hV ω) hA.le) hβ).1 hh
    · have h := htail (x / A) (by positivity)
      rwa [div_mul_cancel₀ _ hA.ne', hex] at h
  obtain ⟨hi, hI⟩ := (pre_count_exponential_moment hWm.ennreal_ofReal hC₁ one_pos htail').2
    p hp (by norm_num; exact hq₁)
  simp_rw [ENNReal.toReal_ofReal (hW _)] at hi hI
  have hpower (ω : Ω) : V ω ^ δ ≤ decay * (1 + W ω) := by
    have heq : decay * (V ω * A) ^ δ = V ω ^ δ := by
      rw [Real.mul_rpow (hV ω) hA.le]
      have hdecay : decay * A ^ δ = 1 := by
        dsimp only [decay, A]
        rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_zero]
        congr 1
        ring
      rw [mul_left_comm, hdecay, mul_one]
    rw [← heq]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    by_cases h : 1 ≤ V ω * A
    · exact (Real.rpow_le_rpow_of_exponent_le h hδβ).trans
        (le_add_of_nonneg_left zero_le_one)
    · exact (Real.rpow_le_one (mul_nonneg (hV ω) hA.le) (le_of_not_ge h) hδ.le).trans (le_add_of_nonneg_right (hW ω))
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp p * Real.exp (p * W ω)) ∂μ := by
      refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_left (hpower ω) hq).trans_eq (by dsimp only [p]; ring)
    _ ≤ ENNReal.ofReal (Real.exp p * (1 + 2 * C₁ * p * 1)) := by
      simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [lintegral_const_mul _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hI) _
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_left (show 1 + 2 * C₁ * p * 1 ≤ Real.exp (2 * C₁ * p) by
        rw [mul_one, add_comm]; exact Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      congr 1
      dsimp only [p, decay]
      ring

end AnomalousScaling
