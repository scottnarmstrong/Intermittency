module

public import QuenchedIntermittency.Gaussian.Support.Nondegenerate
import QuenchedIntermittency.Gaussian.Support.Mollification
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# A smooth compactly supported witness with nonzero divergence

A normalized bump of sufficiently small radius preserves the nonzero divergence at a point of the
compact covariance field. This is the witness for the translation and rotation argument of
Lemma 9.6, Step 2.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling IntermittentField
open QuenchedIntermittency.Separation
open scoped Matrix.Norms.Elementwise Convolution

namespace QuenchedIntermittency.Gaussian

variable {d : ℕ}

theorem sopathDiv_shell_apply (f : ShellField d) (x : Vec d) (j : Fin d) :
    sopathDiv f.val.1 x j = ∑ i, f.deriv x (Pi.single i 1) i j := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let L : Mat d →L[ℝ] ℝ := (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : Mat d →L[ℝ] (Fin d → ℝ))
  exact congrArg (fun A : Vec d →L[ℝ] ℝ ↦ A (Pi.single i 1))
    (L.hasFDerivAt.comp x (f.hasFDerivAt x)).fderiv

private theorem sopathDiv_shell_mollification (f s : ShellField d) (ρ : Vec d → ℝ)
    (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    (hs : ∀ x, s.deriv x = ∫ y, ρ y • f.deriv (x - y)) (x : Vec d) :
    sopathDiv s.val.1 x = (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] sopathDiv f.val.1) x := by
  have hc : Continuous (fun y ↦ ρ y • f.deriv (x - y)) :=
    hρ.smul (f.deriv.continuous.comp (continuous_const.sub continuous_id))
  have hi := hc.integrable_of_hasCompactSupport (μ := (volume : Measure (Vec d)))
    (hρc.smul_right (f' := fun y ↦ f.deriv (x - y)))
  have hdiv := sopath_div_continuous f.contDiff_two
  have hc' : Continuous (fun y ↦ ρ y • sopathDiv f.val.1 (x - y)) :=
    hρ.smul (hdiv.comp (continuous_const.sub continuous_id))
  have hi' := hc'.integrable_of_hasCompactSupport (μ := (volume : Measure (Vec d)))
    (hρc.smul_right (f' := fun y ↦ sopathDiv f.val.1 (x - y)))
  funext j
  let P : Vec d →L[ℝ] ℝ := ContinuousLinearMap.proj j
  rw [sopathDiv_shell_apply, hs]
  change (∑ i, ((∫ y, ρ y • f.deriv (x - y)) (Pi.single i 1)) i j) =
    P (∫ y, ρ y • sopathDiv f.val.1 (x - y))
  rw [← P.integral_comp_comm hi']
  let entry (i : Fin d) : Mat d →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i : Mat d →L[ℝ] (Fin d → ℝ))
  let G (i : Fin d) (y : Vec d) : ℝ := entry i ((ρ y • f.deriv (x - y)) (Pi.single i 1))
  have hL (i : Fin d) :
      ((∫ y, ρ y • f.deriv (x - y)) (Pi.single i 1)) i j = ∫ y, G i y := by
    refine (congrArg (entry i) (ContinuousLinearMap.integral_apply hi (Pi.single i 1))).trans ?_
    exact (@ContinuousLinearMap.integral_comp_comm (Vec d) (Mat d) ℝ _ volume ℝ
      _ _ _ _ _ _ inferInstance _ (inferInstanceAs (CompleteSpace (Fin d → Fin d → ℝ)))
      (entry i) _ ((ContinuousLinearMap.apply ℝ (Mat d) (Pi.single i 1)).integrable_comp hi)).symm

  simp_rw [hL]
  have hGi (i : Fin d) : Integrable (G i) :=
    (entry i).integrable_comp ((ContinuousLinearMap.apply ℝ (Mat d) (Pi.single i 1)).integrable_comp hi)
  calc
    _ = ∫ y, ∑ i, G i y := (integral_finsetSum Finset.univ (fun i _ ↦ hGi i)).symm
    _ = _ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      change (∑ i, ρ y * f.deriv (x - y) (Pi.single i 1) i j) =
        ρ y * sopathDiv f.val.1 (x - y) j
      rw [sopathDiv_shell_apply, Finset.mul_sum]

/-- The centred Gaussian shell-zero support contains a smooth compactly supported shell
whose divergence is nonzero. -/
theorem exists_shellZero_smooth_compact_nonzero_div (M : ABKModel d)
    (hR : IsRotationInvariant M) (hs : PointRangeDependence M)
    (hg : IsCentredGaussianProcess qicm_coord M.P.toMeasure) :
    ∃ f : ShellField d, f ∈ (ShellField.zeroShellLaw M.P).toMeasure.support ∧
      ContDiff ℝ (⊤ : ℕ∞) f.val.1 ∧ HasCompactSupport f.val.1 ∧
      ∃ x : Vec d, sopathDiv f.val.1 x ≠ 0 := by
  obtain ⟨f, hf, hfc, x, hx⟩ := exists_shellZero_compact_covariance_nonzero_div M hR hs hg
  let w := sopathDiv f.val.1
  have hw : Continuous w := sopath_div_continuous f.contDiff_two
  have hpos : 0 < ‖w x‖ := norm_pos_iff.mpr hx
  obtain ⟨r, hr, hclose⟩ := (Metric.continuousAt_iff.1 (hw.continuousAt (x := x))) _ (half_pos hpos)
  let χ : ContDiffBump (0 : Vec d) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let ρ := χ.normed (volume : Measure (Vec d))
  have hρ : ContDiff ℝ (⊤ : ℕ∞) ρ := χ.contDiff_normed
  obtain ⟨s, hsS, hss, hsc, -, hsD⟩ := exists_shellZero_mollification M hg f hf hfc ρ
    hρ χ.hasCompactSupport_normed
  refine ⟨s, hsS, hss, hsc, x, ?_⟩
  have happrox : dist (sopathDiv s.val.1 x) (w x) ≤ ‖w x‖ / 2 := by
    rw [sopathDiv_shell_mollification f s ρ hρ.continuous
      χ.hasCompactSupport_normed hsD]
    refine χ.dist_normed_convolution_le hw.aestronglyMeasurable fun y hy ↦ ?_
    exact (hclose (Metric.mem_ball.1 hy)).le
  intro h
  rw [h, dist_zero_left] at happrox
  exact (not_le_of_gt (half_lt_self hpos)) happrox

end QuenchedIntermittency.Gaussian
