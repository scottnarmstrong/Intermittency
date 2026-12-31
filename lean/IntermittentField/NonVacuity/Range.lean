module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import SpontaneousStochasticity.Frozen.Defs.Gaussian.GaussianShellLaw
public import SpontaneousStochasticity.Frozen.Defs.Gaussian.IsShellProfile
public import SpontaneousStochasticity.Frozen.Gaussian.IsGaussianZeroShellLawGaussianZeroShellLaw
import SpontaneousStochasticity.Gaussian.Sequence.Law
import SpontaneousStochasticity.Gaussian.Profile.Autocorr
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
# AZ's point range of dependence for Gaussian shells (non-vacuity)

For an admissible profile `psi` and `M.P = gaussianShellLaw d γ a psi`, the point values of the zero shell are a
Gaussian process whose covariance vanishes at distance `≥ √d` (`profileAutocorr_eq_zero_of_le`), so the point
σ-algebras of two sets at distance `≥ √d` are independent (AZ Assumption 1.1(ii), `PointRangeDependence M`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3 Algsuperdiff.Frozen.Assumptions AnomalousScaling
open SpontaneousStochasticity SpontaneousStochasticity.Gaussian

namespace IntermittentField.NonVacuity

variable {d : ℕ}

/-- AZ's point-σ-algebra range of dependence (Assumption 1.1(ii)) for Gaussian shells. -/
theorem pointRangeDependence_of_gaussian {psi : Vec d → ℝ} (hpsi : IsShellProfile d psi)
    (a γ : ℝ) (M : ABKModel d) (hM : M.P = gaussianShellLaw d γ a psi) :
    PointRangeDependence M := by
  intro U U' _ _ hsep
  set μ := gaussianZeroShellLaw d a psi
  have hμ := isGaussianZeroShellLaw_gaussianZeroShellLaw hpsi a
  have he : Measurable (fun ω : ℤ → ShellField d => ω 0) := measurable_pi_apply 0
  have hmap : M.P.toMeasure.map (fun ω => ω 0) = μ.toMeasure := by
    have h := congrArg ProbabilityMeasure.toMeasure (zeroShellLaw_shellSequenceLawOf γ μ)
    simp only [ShellField.zeroShellLaw, ProbabilityMeasure.toMeasure_map] at h
    rw [hM]
    exact h
  let S := {x // x ∈ U} × Fin d × Fin d
  let T := {x // x ∈ U'} × Fin d × Fin d
  let g : S ⊕ T → Vec d × Fin d × Fin d := Sum.elim (fun s => (s.1.1, s.2)) (fun t => (t.1.1, t.2))
  let X : S → (ℤ → ShellField d) → ℝ := fun s ω => ω 0 s.1.1 s.2.1 s.2.2
  let Y : T → (ℤ → ShellField d) → ℝ := fun t ω => ω 0 t.1.1 t.2.1 t.2.2
  have hG : IsGaussianProcess (Sum.elim X Y) M.P.toMeasure := by
    have h0 := hμ.gaussian.comp_right g
    constructor
    intro I
    let ev : ShellField d → I → ℝ := fun j r => j (g r.1).1 (g r.1).2.1 (g r.1).2.2
    have hev : Measurable ev := measurable_pi_iff.mpr fun r => ShellField.measurable_eval_entry _ _ _
    have hfun : (fun ω (r : I) => Sum.elim X Y r.1 ω) = ev ∘ fun ω => ω 0 := by
      funext ω r
      rcases r with ⟨r | r, hr⟩ <;> rfl
    refine ⟨?_, ?_⟩
    · change AEMeasurable (fun ω (r : I) => Sum.elim X Y r.1 ω) _
      rw [hfun]; exact (hev.comp he).aemeasurable
    · change IsGaussian (M.P.toMeasure.map (fun ω (r : I) => Sum.elim X Y r.1 ω))
      rw [hfun, ← Measure.map_map hev he, hmap]
      exact (h0.hasGaussianLaw I).isGaussian_map
  have hcov : ∀ s t, cov[X s, Y t; M.P.toMeasure] = 0 := by
    intro s t
    have hx := ShellField.measurable_eval_entry (d := d) s.1.1 s.2.1 s.2.2
    have hy := ShellField.measurable_eval_entry (d := d) t.1.1 t.2.1 t.2.2
    have h1 : cov[X s, Y t; M.P.toMeasure] =
        cov[fun j : ShellField d => j s.1.1 s.2.1 s.2.2,
          fun j : ShellField d => j t.1.1 t.2.1 t.2.2; μ.toMeasure] := by
      rw [← hmap, covariance_map_fun hx.aestronglyMeasurable hy.aestronglyMeasurable
        he.aemeasurable]
    have hK : profileAutocorr psi (t.1.1 - s.1.1) = 0 := by
      apply profileAutocorr_eq_zero_of_le hpsi
      have h := hsep s.1.1 s.1.2 t.1.1 t.1.2
      have hr : vecNorm (t.1.1 - s.1.1) = vecNorm (s.1.1 - t.1.1) := by
        change ‖(WithLp.toLp 2 (t.1.1 - s.1.1) : EuclideanSpace ℝ (Fin d))‖ =
          ‖(WithLp.toLp 2 (s.1.1 - t.1.1) : EuclideanSpace ℝ (Fin d))‖
        rw [WithLp.toLp_sub, WithLp.toLp_sub, norm_sub_rev]
      rw [hr]; exact h
    rw [h1, covariance, hμ.mean_zero, hμ.mean_zero]
    simp only [sub_zero]
    rw [hμ.covariance, hK, mul_zero, zero_mul]
  have hInd := hG.indepFun_of_covariance_eq_zero
    (fun s => ((ShellField.measurable_eval_entry _ _ _).comp he).aemeasurable)
    (fun t => ((ShellField.measurable_eval_entry _ _ _).comp he).aemeasurable) hcov
  rw [IndepFun_iff_Indep] at hInd
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hInd ?_) ?_
  · refine iSup₂_le fun x hx => ?_
    let G : (S → ℝ) → Mat d := fun f i k => f (⟨x, hx⟩, i, k)
    have hGm : Measurable G :=
      Measurable.of_eval fun i => Measurable.of_eval fun k => measurable_pi_apply _
    calc MeasurableSpace.comap (fun ω : ℤ → ShellField d => ω 0 x) inferInstance
        = MeasurableSpace.comap (fun ω s => X s ω) (MeasurableSpace.comap G inferInstance) := by
          rw [MeasurableSpace.comap_comp]; rfl
      _ ≤ _ := MeasurableSpace.comap_mono hGm.comap_le
  · refine iSup₂_le fun x hx => ?_
    let G : (T → ℝ) → Mat d := fun f i k => f (⟨x, hx⟩, i, k)
    have hGm : Measurable G :=
      Measurable.of_eval fun i => Measurable.of_eval fun k => measurable_pi_apply _
    calc MeasurableSpace.comap (fun ω : ℤ → ShellField d => ω 0 x) inferInstance
        = MeasurableSpace.comap (fun ω t => Y t ω) (MeasurableSpace.comap G inferInstance) := by
          rw [MeasurableSpace.comap_comp]; rfl
      _ ≤ _ := MeasurableSpace.comap_mono hGm.comap_le

end IntermittentField.NonVacuity
