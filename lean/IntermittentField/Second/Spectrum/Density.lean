module

public import IntermittentField.Second.Spectrum.Trace
public import Mathlib.Analysis.Analytic.Basic

import IntermittentField.Second.Spectrum.Analytic
import IntermittentField.Second.Spectrum.Inversion
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Regularity of `K̂` and of `f_*` (`sections/10-second.tex:92-99`)

`K̂` and `f_*` are real analytic; the diagonal entries of `K̂`, their trace and `p ↦ f_*(|p|)` are
integrable on `ℝ^d`; and `f_*` is bounded.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Metric Matrix
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ} {M : ABKModel d} {μ₀ : Measure (ShellField d)}
  (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀)
include hlaw

/-- `K̂` is real analytic. -/
theorem sospec_Khat_analytic (hs : PointRangeDependence M) (a b l c : Fin d) :
    AnalyticOnNhd ℝ (sospecKhat μ₀ a b l c) Set.univ :=
  sospec_analytic_fourier (sospec_K_continuous hlaw a b l c)
    (sospec_K_compactSupport hlaw hs a b l c)

/-- `f_*` is real analytic. -/
theorem sospec_F_analytic (hs : PointRangeDependence M) (hd : 2 ≤ d) :
    AnalyticOnNhd ℝ (sospecF μ₀ hd) Set.univ := by
  intro t _
  set e : Vec d := Pi.single (⟨0, by omega⟩ : Fin d) 1 with he
  have hlin : AnalyticAt ℝ (fun s : ℝ ↦ s • e) t :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight e).analyticAt t
  exact (sospec_Khat_analytic hlaw hs _ _ _ _ _ (Set.mem_univ _)).comp hlin

/-- The diagonal entries of `K̂` are integrable. -/
theorem sospec_Khat_diag_integrable (hs : PointRangeDependence M) (a b : Fin d) :
    Integrable (sospecKhat μ₀ a b a b) :=
  sospec_integrable_fourier (sospec_K_continuous hlaw a b a b)
    (sospec_K_compactSupport hlaw hs a b a b) (sospec_Khat_diag_nonneg hlaw hs a b)

theorem sospec_Tr_integrable (hs : PointRangeDependence M) : Integrable (sospecTr μ₀) :=
  integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    sospec_Khat_diag_integrable hlaw hs a b

/-- `p ↦ f_*(|p|)` is integrable on `ℝ^d`. -/
theorem sospec_F_integrable (hs : PointRangeDependence M) (hR : IsRotationInvariant M)
    (hd : 2 ≤ d) : Integrable (fun p : Vec d ↦ sospecF μ₀ hd (Book.Ch02.vecNorm p)) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hm : Continuous fun p : Vec d ↦ sospecF μ₀ hd (Book.Ch02.vecNorm p) := by
    have hF : Continuous (sospecF μ₀ hd) :=
      continuousOn_univ.1 (sospec_F_analytic hlaw hs hd).continuousOn
    refine hF.comp ?_
    unfold Book.Ch02.vecNorm
    fun_prop
  refine (sospec_Tr_integrable hlaw hs).mono' hm.aestronglyMeasurable ?_
  filter_upwards [Measure.ae_ne volume (0 : Vec d)] with p hp
  rw [Real.norm_of_nonneg (sospec_F_nonneg hlaw hs hd _)]
  exact sospec_F_le_Tr hlaw hs hR hd p hp

/-- `f_*` is bounded. -/
theorem sospec_F_bounded (hs : PointRangeDependence M) (hd : 2 ≤ d) :
    ∃ C : ℝ, ∀ t : ℝ, sospecF μ₀ hd t ≤ C := by
  refine ⟨∫ z : Vec d, ‖sospecK μ₀ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ z‖,
    fun t ↦ (le_abs_self _).trans ?_⟩
  unfold sospecF sospecKhat
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
  · exact ((sospec_K_continuous hlaw _ _ _ _).integrable_of_hasCompactSupport
      (sospec_K_compactSupport hlaw hs _ _ _ _)).norm
  · rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)

end IntermittentField
