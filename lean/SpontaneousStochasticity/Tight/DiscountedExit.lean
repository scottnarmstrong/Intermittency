module

public import SpontaneousStochasticity.Frozen.Defs.PathLaw
public import MarkovProcess.Path.ExitTimeShift
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Discounted exit bounds at one viscosity -/

public section

namespace SpontaneousStochasticity.Tight

open Homogenization MarkovProcess MeasureTheory Set
open scoped ENNReal NNReal

/-- Splitting at a deterministic time bounds the exit transform by the
probability of an early exit plus the discount on all later exits. -/
theorem tight_discounted_exit_split {d : ℕ} (P : PathLaw d) (Q : Set (Vec d))
    (hQ : IsOpen Q) {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ≥0) (p : ℝ)
    (hp : P.toMeasure {w | ContinuousPath.exitTime Q w ≤ (t : ℝ≥0∞)} ≤ ENNReal.ofReal p)
    (hp0 : 0 ≤ p) :
    (∫ w, if ContinuousPath.exitTime Q w = ⊤ then 0 else
        Real.exp (-lam * (ContinuousPath.exitTime Q w).toReal) ∂P.toMeasure) ≤
      1 - (1 - Real.exp (-lam * (t : ℝ))) * (1 - p) := by
  let μ := P.toMeasure
  let τ := ContinuousPath.exitTime Q
  let E := {w | τ w ≤ (t : ℝ≥0∞)}
  let f (w) := if τ w = ⊤ then 0 else Real.exp (-lam * (τ w).toReal)
  let a := Real.exp (-lam * (t : ℝ))
  have ha : a ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hlam) (NNReal.coe_nonneg _))
  have hτ : Measurable τ := ContinuousPath.measurable_exitTime Q hQ
  have hE : MeasurableSet E := measurableSet_le hτ measurable_const
  have hfm : Measurable f := Measurable.ite (measurableSet_eq_fun hτ measurable_const)
    measurable_const (Real.continuous_exp.measurable.comp (measurable_const.mul hτ.ennreal_toReal))
  have hf0 (w) : 0 ≤ f w := by
    dsimp only [f]
    split <;> positivity
  have hf1 (w) : f w ≤ 1 := by
    dsimp only [f]
    split
    · exact zero_le_one
    · exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) ENNReal.toReal_nonneg)
  have hfi : Integrable f μ := (integrable_const (1 : ℝ)).mono'
    hfm.aestronglyMeasurable (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 w)]
      exact hf1 w)
  have hi : Integrable (E.indicator (fun _ => 1 - a)) μ :=
    (integrable_const (1 - a)).indicator hE
  have hpoint (w) : f w ≤ a + E.indicator (fun _ => 1 - a) w := by
    by_cases hw : w ∈ E
    · rw [indicator_of_mem hw, add_sub_cancel]
      exact hf1 w
    · rw [indicator_of_notMem hw, add_zero]
      dsimp only [f]
      split
      · exact (Real.exp_pos _).le
      next hfin =>
        apply Real.exp_le_exp.mpr
        have hwt : (t : ℝ≥0∞) ≤ τ w := (not_le.mp hw).le
        exact mul_le_mul_of_nonpos_left (ENNReal.toReal_mono hfin hwt) (neg_nonpos.mpr hlam)
  have hp' : μ.real E ≤ p := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
    rwa [ENNReal.toReal_ofReal hp0] at h
  change (∫ w, f w ∂μ) ≤ 1 - (1 - a) * (1 - p)
  calc
    _ ≤ ∫ w, a + E.indicator (fun _ => 1 - a) w ∂μ :=
      integral_mono hfi ((integrable_const a).add hi) hpoint
    _ = a + μ.real E * (1 - a) := by
      rw [integral_add (integrable_const a) hi, integral_const, integral_indicator_const _ hE]
      simp only [probReal_univ, smul_eq_mul, one_mul]
    _ ≤ a + p * (1 - a) :=
      add_le_add_right (mul_le_mul_of_nonneg_right hp' (sub_nonneg.mpr ha)) _
    _ = _ := by ring

/-- The factor of two in the crude transform estimate can be absorbed at
large scale. At bounded scale, the split bound is uniformly below one. -/
theorem tight_discounted_exit_rate {b c₁ : ℝ} (hb : 0 < b) (hc₁ : 0 < c₁) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ L : ℝ, 1 ≤ L →
      1 - (1 - Real.exp (-b * L)) * (1 - Real.exp (-c₁ * L)) ≤ Real.exp (-c₂ * L) := by
  let a := min b c₁
  have ha : 0 < a := lt_min hb hc₁
  let T := 1 + 2 * Real.log 2 / a
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT : 0 < T := by dsimp [T]; positivity
  let q := 1 - (1 - Real.exp (-b)) * (1 - Real.exp (-c₁))
  have hq₁ : q < 1 := by
    apply sub_lt_self
    exact mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)))
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc₁)))
  have hq₀ : 0 < q := by
    dsimp only [q]
    apply sub_pos.mpr
    have he := (Real.exp_pos (-b)).le
    exact (mul_le_mul_of_nonneg_right (show 1 - Real.exp (-b) ≤ 1 by linarith only [he])
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc₁.le)))).trans_lt
      (by rw [one_mul]; exact sub_lt_self _ (Real.exp_pos _))
  let c₂ := min (a / 2) (-Real.log q / T)
  refine ⟨c₂, lt_min (by positivity) (div_pos (neg_pos.mpr (Real.log_neg hq₀ hq₁)) hT), ?_⟩
  intro L hL
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  by_cases hLT : L ≤ T
  · have hbL : Real.exp (-b * L) ≤ Real.exp (-b) := Real.exp_le_exp.mpr (by
      nlinarith only [mul_nonneg hb.le (sub_nonneg.mpr hL)])
    have hcL : Real.exp (-c₁ * L) ≤ Real.exp (-c₁) := Real.exp_le_exp.mpr (by
      nlinarith only [mul_nonneg hc₁.le (sub_nonneg.mpr hL)])
    calc
      _ ≤ q := sub_le_sub_left (mul_le_mul (sub_le_sub_left hbL _) (sub_le_sub_left hcL _)
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc₁.le)))
        (sub_nonneg.mpr (hbL.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb.le))))) _
      _ = Real.exp (Real.log q) := (Real.exp_log hq₀).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hcT : c₂ * T ≤ -Real.log q :=
          (le_div_iff₀ hT).mp (min_le_right _ _)
        have hc₂ : 0 ≤ c₂ :=
          le_min (by positivity) (div_nonneg (neg_nonneg.mpr (Real.log_neg hq₀ hq₁).le) hT.le)
        rw [neg_mul]
        simpa only [neg_neg] using neg_le_neg ((mul_le_mul_of_nonneg_left hLT hc₂).trans hcT)
  · have hbL : Real.exp (-b * L) ≤ Real.exp (-a * L) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hL₀)
    have hcL : Real.exp (-c₁ * L) ≤ Real.exp (-a * L) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hL₀)
    have hLbig : Real.log 2 ≤ a / 2 * L := by
      have h := (div_le_iff₀ ha).mp (show 2 * Real.log 2 / a ≤ L by
        have hT' := (not_le.mp hLT).le
        dsimp only [T] at hT'
        linarith only [hT'])
      linarith only [h]
    calc
      _ ≤ Real.exp (-b * L) + Real.exp (-c₁ * L) := by
        nlinarith only [mul_nonneg (Real.exp_pos (-b * L)).le (Real.exp_pos (-c₁ * L)).le]
      _ ≤ 2 * Real.exp (-a * L) := by linarith only [add_le_add hbL hcL]
      _ = Real.exp (Real.log 2 - a * L) := by
        rw [neg_mul, Real.exp_neg, Real.exp_sub, Real.exp_log (by norm_num), div_eq_mul_inv]
      _ ≤ Real.exp (-(a / 2) * L) := Real.exp_le_exp.mpr (by linarith only [hLbig])
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hL₀)

end SpontaneousStochasticity.Tight
