module

public import IntermittentField.Second.Spectrum.Cov
public import AnomalousScaling.Fresh.Shell.Stationary
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Root.ExpA.ShellMean
import IntermittentField.Second.Spectrum.Basic
import QuenchedIntermittency.Ext.UpdB.Covariance.BallAverage
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Second moments of one shell and of its ball integrals

Inputs of Step D1 (`sections/13-bshells.tex:173`), for the law `μ₀` of the shell `𝐣₀`: a bound of
the covariance depending only on `d`, and the second moment of the entries of `∫_{B_R} 𝐣₀` as a
double integral of the covariance.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise

namespace QuenchedIntermittency.Covariance

variable {d : ℕ}

/-- The second moments of the entries of `𝐣₀(0)` are bounded by a constant depending on `d` only. -/
private theorem exists_integral_sq_entry_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (a b : Fin d),
      ∫ ω : ℤ → ShellField d, (ω 0 0 a b) ^ 2 ∂M.P.toMeasure ≤ C := by
  obtain ⟨C, hC1, hC⟩ := Root.eLpNorm_shellSize_box_le d 0
  refine ⟨(C * Real.sqrt 2) ^ 2, by positivity, fun M a b ↦ ?_⟩
  have hX := hC M 0 0 0 le_rfl 2 one_le_two
  have hm : Measurable fun ω : ℤ → ShellField d ↦ ω 0 0 a b :=
    (ShellField.measurable_eval_entry 0 a b).comp (measurable_pi_apply 0)
  have hle : eLpNorm (fun ω : ℤ → ShellField d ↦ ω 0 0 a b) (ENNReal.ofReal 2) M.P.toMeasure ≤
      ENNReal.ofReal (C * Real.sqrt 2) := by
    refine (eLpNorm_mono_enorm hm.aestronglyMeasurable fun ω ↦ ?_).trans hX
    have h1 : ENNReal.ofReal (Root.shellWeight 0 (ω 0) 0) ≤
        Root.shellSize M.gamma 0 (closedBall 0 (0 * (3 : ℝ) ^ (0 : ℤ))) (ω 0) := by
      simp only [Root.shellSize, Int.cast_zero, mul_zero, neg_zero, Real.rpow_zero,
        ENNReal.ofReal_one, one_mul]
      exact le_iSup₂ (f := fun x (_ : x ∈ closedBall (0 : Vec d) (0 * (3 : ℝ) ^ (0 : ℤ))) ↦
        ENNReal.ofReal (Root.shellWeight 0 (ω 0) x)) 0 (by simp)
    rw [Real.enorm_eq_ofReal_abs, enorm_eq_self]
    refine (ENNReal.ofReal_le_ofReal ?_).trans h1
    refine (Book.Ch02.abs_entry_le_matrixOperatorNorm _ a b).trans ?_
    have h2 := ShellField.matrixDerivativeNorm_nonneg (ShellField.deriv (ω 0) 0)
    have h3 := ShellField.matrixSecondDerivativeNorm_nonneg (ShellField.secondDeriv (ω 0) 0)
    simp only [Root.shellWeight, zpow_zero, one_mul, mul_zero]
    linarith
  rw [show ENNReal.ofReal 2 = 2 by simp] at hle
  have hmem : MemLp (fun ω : ℤ → ShellField d ↦ ω 0 0 a b) 2 M.P.toMeasure :=
    hle.trans_lt ENNReal.ofReal_lt_top
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (by positivity), hmem.eLpNorm_eq_integral_rpow_norm (by simp) (by simp),
    ENNReal.toReal_ofReal (by positivity)] at h
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
  have h0 : 0 ≤ ∫ ω : ℤ → ShellField d, (ω 0 0 a b) ^ 2 ∂M.P.toMeasure :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have := pow_le_pow_left₀ (by positivity) h 2
  rwa [← Real.rpow_natCast, ← Real.rpow_mul h0, show (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 by norm_num,
    Real.rpow_one] at this

/-- The covariance of the entries of `𝐣₀` is bounded by a constant depending on `d` only. -/
theorem exists_abs_sospecK_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (a b l c : Fin d) (z : Vec d),
      |sospecK (M.P.toMeasure.map fun ω ↦ ω 0) a b l c z| ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_integral_sq_entry_le d
  refine ⟨C, hC, fun M a b l c z ↦ ?_⟩
  set μ₀ := M.P.toMeasure.map fun ω ↦ ω 0 with hμ
  have hsq (w : Vec d) (a b : Fin d) : ∫ j : ShellField d, j w a b * j w a b ∂μ₀ ≤ C := by
    rw [sospec_cov_translate hμ.symm, sub_self]
    refine le_of_eq_of_le ?_ (h M a b)
    unfold sospecK
    rw [hμ, integral_map (measurable_pi_apply 0).aemeasurable
      ((ShellField.measurable_eval_entry _ a b).mul
        (ShellField.measurable_eval_entry _ a b)).aestronglyMeasurable]
    simp only [sq]
  have hi := sospec_integrable_mul (M := M) hμ.symm
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ j : ShellField d, |j z a b * j 0 l c| ∂μ₀
      ≤ ∫ j : ShellField d, (j z a b * j z a b + j 0 l c * j 0 l c) / 2 ∂μ₀ := by
        refine integral_mono (hi z 0 a b l c).abs
          (((hi z z a b a b).add (hi 0 0 l c l c)).div_const 2) fun j ↦ ?_
        rw [abs_mul]
        nlinarith [sq_nonneg (|j z a b| - |j 0 l c|), abs_mul_abs_self (j z a b),
          abs_mul_abs_self (j 0 l c)]
    _ ≤ C := by
        rw [integral_div, integral_add (hi z z a b a b) (hi 0 0 l c l c)]
        linarith [hsq z a b, hsq 0 l c]

variable {M : ABKModel d} {μ₀ : Measure (ShellField d)}

/-- The entries of a shell field are integrable on balls. -/
theorem integrableOn_entry_ball (j : ShellField d) (a b : Fin d) (R : ℝ) :
    IntegrableOn (fun x ↦ j x a b) (euclideanBall (0 : Vec d) R) :=
  (((ShellField.contDiff_two j).continuous.matrix_elem a b).continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : Vec d) |R|)).mono_set
      ((euclideanBall_subset_euclideanClosedBall_abs 0 R).trans
        (euclideanClosedBall_subset_metricClosedBall (abs_nonneg R)))

/-- The second moment of an entry of `∫_{B_R} 𝐣₀` exists, and is the double integral of the
covariance. -/
theorem ballIntegral_sq (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀) (a b : Fin d) (R : ℝ) :
    Integrable (fun j : ShellField d ↦ (∫ x in euclideanBall (0 : Vec d) R, j x a b) ^ 2) μ₀ ∧
      ∫ j : ShellField d, (∫ x in euclideanBall (0 : Vec d) R, j x a b) ^ 2 ∂μ₀ =
        ∫ y in euclideanBall (0 : Vec d) R, ∫ x in euclideanBall (0 : Vec d) R,
          sospecK μ₀ a b a b (x - y) := by
  have hprob : IsProbabilityMeasure μ₀ :=
    ⟨by rw [← hlaw, Measure.map_apply (measurable_pi_apply 0) .univ]; simp⟩
  set B := euclideanBall (0 : Vec d) R
  have hfin : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using volume_euclideanBall_lt_top R⟩
  let F : ShellField d × (Vec d × Vec d) → ℝ := fun q ↦ q.1 q.2.2 a b * q.1 q.2.1 a b
  have hev : Measurable (Function.uncurry fun (x : Vec d) (j : ShellField d) ↦ j x a b) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun j ↦ (ShellField.contDiff_two j).continuous.matrix_elem a b)
      fun x ↦ ShellField.measurable_eval_entry x a b
  have hFm : Measurable F :=
    (hev.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)).mul
      (hev.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst))
  have hsq (j : ShellField d) : ∫ p, F (j, p) ∂((volume.restrict B).prod (volume.restrict B)) =
      (∫ x in B, j x a b) ^ 2 := by
    rw [sq, ← integral_prod_mul]
    exact integral_congr_ae (.of_forall fun p ↦ mul_comm _ _)
  have hFi : Integrable F (μ₀.prod ((volume.restrict B).prod (volume.restrict B))) := by
    refine (integrable_prod_iff hFm.aestronglyMeasurable).2 ⟨.of_forall fun j ↦ ?_, ?_⟩
    · exact ((integrableOn_entry_ball j a b R).mul_prod (integrableOn_entry_ball j a b R)).congr
        (.of_forall fun p ↦ mul_comm _ _)
    · obtain ⟨G, hG, hb⟩ := sospec_dominator M |R|
      rw [hlaw] at hG hb
      refine ((hG.integrable_mul hG).mul_const
        ((volume.restrict B).prod (volume.restrict B) |>.real Set.univ)).mono'
          hFm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
      filter_upwards [hb] with j hj
      have hB (x : Vec d) (hx : x ∈ B) : |j x a b| ≤ G j :=
        (Book.Ch02.abs_entry_le_matrixOperatorNorm _ a b).trans (hj x (mem_closedBall_zero_iff.1
          (euclideanClosedBall_subset_metricClosedBall (abs_nonneg R)
            (euclideanBall_subset_euclideanClosedBall_abs 0 R hx)))).1
      refine norm_integral_le_of_norm_le_const ?_
      rw [Measure.prod_restrict]
      refine (ae_restrict_iff' ((isOpen_euclideanBall 0 R).measurableSet.prod
        (isOpen_euclideanBall 0 R).measurableSet)).2 (.of_forall fun p hp ↦ ?_)
      rw [norm_norm, norm_mul]
      exact mul_le_mul (hB _ hp.2) (hB _ hp.1) (abs_nonneg _) ((abs_nonneg _).trans (hB _ hp.2))
  refine ⟨by simpa only [hsq] using hFi.integral_prod_left, ?_⟩
  have hcov (p : Vec d × Vec d) : ∫ j, F (j, p) ∂μ₀ = sospecK μ₀ a b a b (p.2 - p.1) :=
    sospec_cov_translate hlaw p.2 p.1 a b a b
  have hKi := hFi.integral_prod_right
  simp only [hcov] at hKi
  simp only [← hsq]
  rw [← integral_prod F hFi, integral_prod_symm F hFi]
  simp only [hcov]
  exact integral_prod _ hKi

end QuenchedIntermittency.Covariance
