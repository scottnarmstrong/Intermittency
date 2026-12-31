module

public import IntermittentField.Inviscid.Derivative.L1
public import IntermittentField.Inviscid.Derivative.Measurable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Joint measurability of `‖u̇^t‖_{L¹(D)}` in `(t, ω)` (07:73, 07:78)

The map `u ↦ ∫_D |u|` is Lipschitz from `H¹₀(D)` (indeed from `L²(D)`) to `ℝ`, so `‖u̇^t‖_{L¹}` is jointly
measurable as a continuous function of the jointly measurable `u̇^t`; this is the measurability used for
Tonelli in (e.inv.L1). -/

public section

open MeasureTheory AnomalousScaling Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

private theorem ivderiv_integral_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (h : Lp ℝ 2 μ) :
    ∫ x, |h x| ∂μ ≤ ‖h‖ * (μ.real Set.univ) ^ (1 / 2 : ℝ) := by
  have hm : MemLp h 2 μ := Lp.memLp h
  have hf : AEStronglyMeasurable h μ := Lp.aestronglyMeasurable h
  have hi : Integrable h μ := hm.integrable one_le_two
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) (f := h) (p := 1) (q := 2)
    (by norm_num) hf
  rw [eLpNorm_one_eq_lintegral_enorm hf] at h1
  have h2 : ENNReal.ofReal (∫ x, |h x| ∂μ) = ∫⁻ x, ‖h x‖ₑ ∂μ := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm hi]
    simp
  have h3 : ENNReal.ofReal (∫ x, |h x| ∂μ) ≤ eLpNorm h 2 μ * μ Set.univ ^ (1 / 2 : ℝ) := by
    rw [h2]
    have e : (1 : ℝ) / ENNReal.toReal 1 - 1 / ENNReal.toReal 2 = 1 / 2 := by norm_num
    rwa [e] at h1
  calc ∫ x, |h x| ∂μ = (ENNReal.ofReal (∫ x, |h x| ∂μ)).toReal :=
        (ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)).symm
    _ ≤ (eLpNorm h 2 μ * μ Set.univ ^ (1 / 2 : ℝ)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hm.eLpNorm_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))) h3
    _ = ‖h‖ * (μ.real Set.univ) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow]; rfl

/-- `u ↦ ∫_D |u|` is continuous on `H¹₀(D)`. -/
theorem ivderiv_continuous_L1 :
    Continuous fun u : ZeroTraceSobolev (cube (0 : Vec d) 0) ↦
      ∫ x in cube (0 : Vec d) 0, |ZeroTraceSobolev.toL2 u x| := by
  set μ := volumeMeasureOn (cube (0 : Vec d) 0)
  set c := (μ.real Set.univ) ^ (1 / 2 : ℝ)
  have hI (u : ZeroTraceSobolev (cube (0 : Vec d) 0)) :
      Integrable (fun x ↦ |ZeroTraceSobolev.toL2 u x|) μ :=
    ((Lp.memLp (ZeroTraceSobolev.toL2 u)).integrable one_le_two).abs
  refine (LipschitzWith.of_dist_le_mul (K := (⟨c, by positivity⟩ : NNReal)) fun u u' ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  calc _ = |∫ x, (|ZeroTraceSobolev.toL2 u x| - |ZeroTraceSobolev.toL2 u' x|) ∂μ| := by
        rw [integral_sub (hI u) (hI u')]
    _ ≤ ∫ x, |ZeroTraceSobolev.toL2 (u - u') x| ∂μ := by
        refine (abs_integral_le_integral_abs).trans (integral_mono_ae ?_ ?_ ?_)
        · exact ((hI u).sub (hI u')).abs
        · exact ((Lp.memLp (ZeroTraceSobolev.toL2 (u - u'))).integrable one_le_two).abs
        · filter_upwards [Lp.coeFn_sub (ZeroTraceSobolev.toL2 u) (ZeroTraceSobolev.toL2 u')] with x hx
          rw [map_sub, hx, Pi.sub_apply]
          exact abs_abs_sub_abs_le_abs_sub _ _
    _ ≤ ‖ZeroTraceSobolev.toL2 (u - u')‖ * c := ivderiv_integral_abs_le _
    _ ≤ ‖u - u'‖ * c := by
        gcongr
        exact ZeroTraceSobolev.norm_toL2_le _
    _ = _ := by rw [mul_comm]; rfl

/-- `(t, ω) ↦ ‖u̇^t‖_{L¹(D)}` is jointly measurable on `(0, ∞) × shells` (07:73, for Tonelli in
(e.inv.L1)). -/
theorem ivderiv_measurable_L1 (e : Vec d) :
    Measurable fun p : {v : ℝ // 0 < v} × (ℤ → ShellField d) ↦ ivderiv_L1 e p.2 p.1.1 :=
  (ivderiv_continuous_L1.comp_stronglyMeasurable (ivderiv_measurable e)).measurable

end IntermittentField
