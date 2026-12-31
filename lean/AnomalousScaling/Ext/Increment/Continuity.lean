module

public import AnomalousScaling.Frozen.Defs.solutionFun
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Model.BlockLinear.Linearity
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.InteriorContinuity
import Mathlib.MeasureTheory.Integral.Average

/-!
# Interior values of cutoff solutions

The homogeneous cutoff solutions of AZ Section 14.2 have continuous
representatives. The zero-trace equation gives their slope dependence.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open scoped ENNReal Topology

namespace AnomalousScaling

variable {d : ℕ} [NeZero d] {U : Set (Vec d)}

/-- A homogeneous cutoff solution has an integrable continuous representative on its domain. -/
theorem exists_cutoffSolution_continuousOn (hd : 2 ≤ d) (hUc : IsOpenBoundedConvexDomain U)
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {ν : ℝ} (hν : 0 < ν)
    (l : ℤ) (ω : ℤ → ShellField d) (ξ : Vec d) :
    ∃ v : Vec d → ℝ, ContinuousOn v U ∧ IntegrableOn v U ∧
      v =ᵐ[volume.restrict U]
        TwoLevel.solutionFun U hU (coeffField ν l ω)
          (coeffField_isUniformlyElliptic hν l ω hU.2.1) ξ 0 := by
  let a := coeffField ν l ω
  let ha := coeffField_isUniformlyElliptic hν l ω hU.2.1
  obtain ⟨u, -, hu, -, hweak⟩ := Weighted.exists_h1_of_isWeakSolution hUc
    ((eq_solution_iff U hU a ha ξ 0 _).1 rfl)
  have hscalar : IsScalarForcedWeakSolution a U (fun _ ↦ 0) u := by
    refine ⟨MemLp.zero, fun φ ↦ ?_⟩
    rw [show (∫ x in U, (0 : ℝ) * φ.toH1Function.toFun x) = 0 by simp]
    refine (hweak φ).trans ?_
    have hzero : (fun x ↦ vecDot ((0 : VectorL2 U) x) (φ.toH1Function.grad x))
        =ᵐ[volume.restrict U] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict U)] with x hx
      rw [hx]
      exact zero_dotProduct _
    rw [integral_congr_ae hzero, integral_zero, neg_zero]
  obtain ⟨v, hvc, hva, -⟩ := continuousOn_of_weakSolution_continuousCoeff hd hU.1 hν
    (FirstOrder.osa_symmPart_coeffField ν l ω)
    (((continuous_coeffField ν l ω).sub continuous_const).continuousOn)
    (show MemScalarLInfOn U (fun _ ↦ 0) from MemLp.zero) hscalar
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
  exact ⟨v, hvc, (u.memL2.integrable one_le_two).congr hva.symm, hva.trans hu⟩

/-- A solution with arbitrary slope is the sum of the coordinate solutions, almost everywhere. -/
theorem solutionFun_ae_sum_single (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    {a : CoeffField d} (ha : IsUniformlyElliptic U a) (ξ : Vec d) :
    TwoLevel.solutionFun U hU a ha ξ 0 =ᵐ[volume.restrict U]
      fun x ↦ ∑ i, ξ i * TwoLevel.solutionFun U hU a ha (Pi.single i 1) 0 x := by
  let w (ζ : Vec d) := solutionZeroTrace U hU a ha ζ 0
  have hw (c : ℝ) (ζ η : Vec d) : w (c • ζ + η) = c • w ζ + w η := by
    simpa only [smul_zero, add_zero] using
      Model.solutionZeroTrace_smul_add hU ha c ζ η 0 0
  have hw0 : w 0 = 0 := by
    simpa only [one_smul, add_zero, left_eq_add] using hw 1 0 0
  let T : Vec d →ₗ[ℝ] ZeroTraceSobolev U :=
    { toFun := w
      map_add' := fun ζ η ↦ by simpa only [one_smul] using hw 1 ζ η
      map_smul' := fun c ζ ↦ by
        simpa only [add_zero, hw0, RingHom.id_apply] using hw c ζ 0 }
  let L := ZeroTraceSobolev.toL2.toLinearMap.comp T
  have hξ : (∑ i : Fin d, ξ i • Pi.single i (1 : ℝ)) = ξ := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hL : L ξ = ∑ i : Fin d, ξ i • L (Pi.single i 1) := by
    conv_lhs => rw [← hξ, map_sum]
    simp only [map_smul]
  have hLp := (Lp.coeFn_finsetSum Finset.univ (fun i : Fin d ↦ ξ i • L (Pi.single i 1))).trans
    (eventuallyEq_sum fun i _ ↦ Lp.coeFn_smul (ξ i) (L (Pi.single i 1)))
  rw [← hL] at hLp
  filter_upwards [hLp] with x hx
  simp only [Finset.sum_apply, Pi.smul_apply] at hx
  simp only [TwoLevel.solutionFun]
  change (∑ i, ξ i * x i) + L ξ x = _
  rw [hx, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi : vecDot (Pi.single i (1 : ℝ)) x = x i := by
    simp [vecDot, Pi.single_apply]
  rw [hi]
  change ξ i * x i + ξ i * _ = ξ i * (x i + _)
  rw [mul_add]
  rfl

omit [NeZero d] in
/-- At an interior point, ball averages recover the value of an integrable continuous
representative. -/
theorem tendsto_increment_ballAverage {f v : Vec d → ℝ} (hU : IsOpen U)
    (hv : ContinuousOn v U) (hvi : IntegrableOn v U) (hfv : f =ᵐ[volume.restrict U] v)
    {x : Vec d} (hx : x ∈ U) :
    Tendsto (fun ε ↦ ⨍ y in Metric.ball x ε, f y) (𝓝[>] 0) (𝓝 (v x)) := by
  refine Metric.tendsto_nhds.2 fun η hη ↦ ?_
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousWithinAt_iff.1 (hv x hx) (η / 2) (half_pos hη)
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hU x hx
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hρ)] with ε hε
  have hB := (Metric.ball_subset_ball (le_of_lt (lt_min_iff.1 hε.2).2)).trans hsub
  have hfin : volume (Metric.ball x ε) < ⊤ := Metric.isBounded_ball.measure_lt_top
  have hpos : 0 < volume.real (Metric.ball x ε) := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self hε.1⟩).ne' hfin.ne
  rw [average_congr (ae_restrict_of_ae_restrict_of_subset hB hfv), setAverage_eq]
  have : IsFiniteMeasure (volume.restrict (Metric.ball x ε)) := isFiniteMeasure_restrict.2 hfin.ne
  have hdiff : (volume.real (Metric.ball x ε))⁻¹ * (∫ y in Metric.ball x ε, v y) - v x =
      (volume.real (Metric.ball x ε))⁻¹ * ∫ y in Metric.ball x ε, (v y - v x) := by
    rw [integral_sub (hvi.mono_set hB) (integrable_const _), setIntegral_const, smul_eq_mul,
      mul_sub, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  rw [Real.dist_eq, smul_eq_mul, hdiff, ← Real.norm_eq_abs, norm_mul,
    Real.norm_of_nonneg (inv_nonneg.2 hpos.le)]
  calc
    _ ≤ (volume.real (Metric.ball x ε))⁻¹ * (η / 2 * volume.real (Metric.ball x ε)) := by
      refine mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const hfin ?_)
        (inv_nonneg.2 hpos.le)
      intro y hy
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact (hdist (hB hy) ((Metric.mem_ball.1 hy).trans (lt_min_iff.1 hε.2).1)).le
    _ = η / 2 := by field_simp
    _ < η := half_lt_self hη

end AnomalousScaling
