module

public import IntermittentField.Frozen.Defs.incrementMoment
import IntermittentField.Ext.Increments.Observable

/-! Finiteness at the endpoint follows by Fatou along radii in the depth-four interval. -/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- A common moment bound on the depth-four interval extends to its right endpoint. -/
theorem inc_endpoint_le {d : ℕ} [NeZero d] (M : ABKModel d)
    {U : (ℤ → ShellField d) → Vec d → Vec d → ℝ}
    (hU : Measurable (fun z : (ℤ → ShellField d) × Vec d × Vec d ↦ U z.1 z.2.1 z.2.2))
    (hUc : ∀ ω, Continuous (fun z : Vec d × Vec d ↦ U ω z.1 z.2))
    (hEq : ∀ᵐ ω ∂M.P.toMeasure, ∀ e, U ω e = inviscidSolution 0 e ω)
    {p : ℝ} (hp : 2 ≤ p) (e v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {C : ℝ≥0∞}
    (hC : ∀ r : ℝ, ∀ hr : r ∈ Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ)),
      (3 : ℝ) ^ (-5 : ℤ) ≤ r → r < (3 : ℝ) ^ (-4 : ℤ) → incrementMoment M p hp r hr e v ≤ C) :
    incrementMoment M p hp ((3 : ℝ) ^ (-4 : ℤ)) ⟨by norm_num, le_rfl⟩ e v ≤ C := by
  let μ := M.P.toMeasure
  let r₀ : ℝ := (3 : ℝ) ^ (-4 : ℤ)
  let r₁ : ℝ := (3 : ℝ) ^ (-5 : ℤ)
  have hr₁ : 0 < r₁ := by norm_num [r₁]
  have hΔ : 0 < r₀ - r₁ := by norm_num [r₀, r₁]
  let r (n : ℕ) := r₀ - (r₀ - r₁) * (1 / ((n : ℝ) + 1))
  have hr (n : ℕ) : r₁ ≤ r n ∧ r n < r₀ := by
    have H : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h := mul_le_mul_of_nonneg_left H hΔ.le
    have h' : 0 < (r₀ - r₁) * (1 / ((n : ℝ) + 1)) := by positivity
    dsimp [r]
    constructor <;> linarith
  have ht : Tendsto r atTop (𝓝 r₀) := by
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds (x := r₀)).sub (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (r₀ - r₁))
  let e₀ : Vec d := WithLp.ofLp e.val
  let v₀ : Vec d := WithLp.ofLp v.val
  let F (t : ℝ) (ω : ℤ → ShellField d) :=
    ENNReal.ofReal (volumeAverage (cube 0 (-2)) (fun x ↦ |U ω e₀ (x + t • v₀) - U ω e₀ x| ^ p))
  obtain ⟨hm, hc⟩ := inc_observable hU hUc (zero_lt_two.trans_le hp).le
  have hm' (t : ℝ) : Measurable (F t) :=
    ENNReal.measurable_ofReal.comp (hm.comp (measurable_id.prodMk (measurable_const (a := (e₀, t • v₀)))))
  have heq (t : ℝ) (ht : t ∈ Set.Ioc 0 r₀) :
      incrementMoment M p hp t ht e v = ∫⁻ ω, F t ω ∂μ := by
    refine lintegral_congr_ae (hEq.mono fun ω hw ↦ ?_)
    have hv : WithLp.ofLp (radialDisplacement t ht v).val = t • v₀ := rfl
    simp only [inviscidIncrement, F, hv, hw, e₀]
  have hr₀ : r₀ ∈ Set.Ioc 0 r₀ := ⟨by norm_num [r₀], le_rfl⟩
  change incrementMoment M p hp r₀ hr₀ e v ≤ C
  rw [heq r₀ hr₀]
  calc
    _ = ∫⁻ ω, liminf (fun n ↦ F (r n) ω) atTop ∂μ := by
      refine lintegral_congr fun ω ↦ ?_
      have hc' : Continuous (fun t : ℝ ↦ F t ω) := ENNReal.continuous_ofReal.comp
        ((hc ω).comp (continuous_const.prodMk (continuous_id.smul continuous_const)))
      exact ((hc'.tendsto r₀).comp ht).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ ω, F (r n) ω ∂μ) atTop := lintegral_liminf_le (fun n ↦ hm' (r n))
    _ ≤ C := by
      apply liminf_le_of_frequently_le'
      exact (Eventually.of_forall fun n ↦ by
        have hdom : r n ∈ Set.Ioc 0 r₀ := ⟨hr₁.trans_le (hr n).1, (hr n).2.le⟩
        rw [← heq _ hdom]
        exact hC _ hdom (hr n).1 (hr n).2).frequently

end IntermittentField
