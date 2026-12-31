module

public import IntermittentField.Second.Spectrum.Trace

import IntermittentField.Second.Spectrum.Density
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The constant `I₀₁` (`sections/10-second.tex:99`)

`I₀₁ = (2π)^{-d} ∫ f_*(|u|) f_*(|u|/3) du` converges and is nonnegative. It is positive as soon as
`f_*` does not vanish identically on `[0, ∞)`; that non-degeneracy (which uses J4) is
`sospec_F_ne_zero` in `Spectrum/Nondegenerate.lean`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Metric Matrix Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ} {M : ABKModel d} {μ₀ : Measure (ShellField d)}
  (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀)
include hlaw

/-- `I₀₁ = (2π)^{-d} ∫ f_*(|u|) f_*(|u|/3) du`. -/
@[expose] noncomputable def sospecI01 (μ₀ : Measure (ShellField d)) (hd : 2 ≤ d) : ℝ :=
  ((2 * Real.pi) ^ d)⁻¹ * ∫ u : Vec d,
    sospecF μ₀ hd (Book.Ch02.vecNorm u) * sospecF μ₀ hd (Book.Ch02.vecNorm u / 3)

theorem sospec_I01_integrable (hs : PointRangeDependence M) (hR : IsRotationInvariant M)
    (hd : 2 ≤ d) : Integrable (fun u : Vec d ↦
      sospecF μ₀ hd (Book.Ch02.vecNorm u) * sospecF μ₀ hd (Book.Ch02.vecNorm u / 3)) := by
  obtain ⟨C, hC⟩ := sospec_F_bounded hlaw hs hd
  have hF : Continuous (sospecF μ₀ hd) :=
    continuousOn_univ.1 (sospec_F_analytic hlaw hs hd).continuousOn
  have hv : Continuous fun u : Vec d ↦ Book.Ch02.vecNorm u := by
    unfold Book.Ch02.vecNorm
    fun_prop
  refine (sospec_F_integrable hlaw hs hR hd).mul_bdd (c := C)
    (hF.comp (hv.div_const 3)).aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (sospec_F_nonneg hlaw hs hd _)]
  exact hC _

theorem sospec_I01_nonneg (hs : PointRangeDependence M) (hd : 2 ≤ d) :
    0 ≤ sospecI01 μ₀ hd :=
  mul_nonneg (by positivity) (integral_nonneg fun _ ↦
    mul_nonneg (sospec_F_nonneg hlaw hs hd _) (sospec_F_nonneg hlaw hs hd _))

/-- Reduction of `I₀₁ > 0` to the non-degeneracy of `f_*`: the zeros of the analytic function
`f_*` are isolated. -/
theorem sospec_I01_pos_of_F_ne_zero (hs : PointRangeDependence M) (hR : IsRotationInvariant M)
    (hd : 2 ≤ d) (hne : ∃ t, sospecF μ₀ hd t ≠ 0) : 0 < sospecI01 μ₀ hd := by
  refine (sospec_I01_nonneg hlaw hs hd).lt_of_ne fun h0 ↦ ?_
  have han := sospec_F_analytic hlaw hs hd
  have hF : Continuous (sospecF μ₀ hd) := continuousOn_univ.1 han.continuousOn
  have hv : Continuous fun u : Vec d ↦ Book.Ch02.vecNorm u := by
    unfold Book.Ch02.vecNorm
    fun_prop
  have hz : (fun u : Vec d ↦
      sospecF μ₀ hd (Book.Ch02.vecNorm u) * sospecF μ₀ hd (Book.Ch02.vecNorm u / 3)) = 0 := by
    refine (Continuous.ae_eq_iff_eq volume ((hF.comp hv).mul (hF.comp (hv.div_const 3)))
      continuous_const).1 ?_
    refine (integral_eq_zero_iff_of_nonneg (fun u ↦ mul_nonneg (sospec_F_nonneg hlaw hs hd _)
      (sospec_F_nonneg hlaw hs hd _)) (sospec_I01_integrable hlaw hs hR hd)).1 ?_
    exact (mul_eq_zero.1 h0.symm).resolve_left (by positivity)
  have hprod : ∀ s ∈ Ioi (0 : ℝ), sospecF μ₀ hd s * sospecF μ₀ hd (s / 3) = 0 := by
    intro s hs0
    have hvs : Book.Ch02.vecNorm (Pi.single (⟨0, by omega⟩ : Fin d) s : Vec d) = s := by
      unfold Book.Ch02.vecNorm
      simp [abs_of_pos (mem_Ioi.1 hs0)]
    have h := congrFun hz (Pi.single (⟨0, by omega⟩ : Fin d) s)
    simpa only [hvs, Pi.zero_apply] using h
  have hdiv : AnalyticOnNhd ℝ (fun s ↦ sospecF μ₀ hd (s / 3)) univ := fun s _ ↦ by
    exact AnalyticAt.comp (g := sospecF μ₀ hd) (f := fun s : ℝ ↦ s / 3) (x := s)
      (han _ (mem_univ _)) (analyticAt_id.div analyticAt_const (by norm_num))
  have hzero : ∀ s₀ : ℝ, sospecF μ₀ hd =ᶠ[nhds s₀] 0 → False := by
    intro s₀ h
    have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ _) h
    obtain ⟨t, ht⟩ := hne
    exact ht (this (mem_univ t))
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (han.mono (subset_univ (Ioi (0 : ℝ))))
    (hdiv.mono (subset_univ _)) hprod isPreconnected_Ioi with h | h
  · exact hzero 1 (Filter.eventually_of_mem (Ioi_mem_nhds one_pos) h)
  · refine hzero (1 / 3) (Filter.eventually_of_mem (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))
      fun s hs0 ↦ ?_)
    have := h (3 * s) (mem_Ioi.2 (by have := mem_Ioi.1 hs0; positivity))
    simpa using this

end IntermittentField
