module

public import AZCondensed.Fresh.AppShell.Representative
public import AZCondensed.Fresh.AppShell.ShellLaw
import Mathlib.MeasureTheory.Integral.Average

/-! Dependence on the one shell and reflection of its pointwise response.
Adapted from `AnomalousScaling/Prelim/Shell/PointValue.lean`. -/

public section

open MeasureTheory Homogenization Filter Set
open Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form
open scoped ENNReal RealInnerProductSpace Topology Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ} [NeZero d]

theorem continuous_one_shell_column_integral (z : Vec d) (m : ℤ)
    {U : Set (Vec d)} (hU : MeasurableSet U) (hUQ : U ⊆ cube z m) (i k : Fin d) :
    Continuous (fun j : ShellField d ↦ ∫ y in U, oneShellTensor z m j y i k) := by
  let Q := cube z m
  let μ : Measure (Vec d) := volume.restrict Q
  have hfin : μ U ≠ ⊤ := ((Measure.restrict_apply_le _ _).trans_lt
    ((measure_mono hUQ).trans_lt (Model.cube_isDomain z m).2.1.measure_lt_top)).ne
  let K : HilbertVectorL2 Q := indicatorConstLp 2 hU hfin (HilbertVec.ofVec (basisVec i))
  let D (j : ShellField d) := ZeroTraceSobolev.gradient (oneShellSolution z m j (Pi.single k 1))
  have h (j : ShellField d) : ⟪K, D j⟫ = ∫ y in U, oneShellTensor z m j y i k := by
    rw [L2.inner_indicatorConstLp_eq_setIntegral_inner, Measure.restrict_restrict hU,
      Set.inter_eq_left.2 hUQ]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hUQ
      (coeFn_hilbertVectorL2ToVectorL2 (D j))] with y hy
    change ⟪HilbertVec.ofVec (basisVec i), D j y⟫ =
      hilbertVectorL2ToVectorL2 (D j) y i
    rw [hy, HilbertVec.inner_def, HilbertVec.toVec_ofVec]
    simp [vecDot, basisVec_apply]
  simp_rw [← h]
  exact continuous_const.inner (continuous_one_shell_gradient z m (Pi.single k 1))

/-- The pointwise representative depends measurably on the supplying shell. -/
theorem measurable_one_shell_tensor_at (z : Vec d) (m : ℤ) (x : cube z m) :
    Measurable (fun j : ShellField d ↦ oneShellTensorAt z m j x) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro k
  let Q := cube z m
  have hQ := (Model.cube_isDomain z m).1
  let B (n : ℕ) := euclideanBall x.1 ((n : ℝ) + 1)⁻¹
  let U (n : ℕ) := Q ∩ B n
  let A (n : ℕ) (j : ShellField d) := (volume (U n)).toReal⁻¹ *
    ∫ y in U n, oneShellTensor z m j y i k
  have hm (n : ℕ) : Measurable (A n) :=
    (continuous_const.mul (continuous_one_shell_column_integral z m
      (hQ.measurableSet.inter ((isOpen_euclideanBall _ _).measurableSet)) Set.inter_subset_left i k)).measurable
  refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun j ↦ ?_)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hQ x.1 x.2
  have hs : euclideanBall x.1 r ⊆ Q := (euclideanBall_subset_metricBall hr).trans hball
  let V (y : Vec d) := shrinkingAverageLimit (fun t ↦ oneShellTensor z m j t i k) y
  have hC : ContinuousOn V Q := continuousOn_iff_continuous_domRestrict.2
    ((continuous_apply k).comp ((continuous_apply i).comp (one_shell_tensor_at_continuous_ae_eq z m j).1))
  have hAe : V =ᵐ[volume.restrict Q] fun y ↦ oneShellTensor z m j y i k := by
    filter_upwards [(one_shell_tensor_at_continuous_ae_eq z m j).2, ae_restrict_mem hQ.measurableSet]
      with y h hy
    exact congrFun (congrFun (h hy) i) k
  refine (tendsto_shrinkingBallAverage hr (hC.mono hs)
    (ae_restrict_of_ae_restrict_of_subset hs hAe)).congr' ?_
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < r from hr))] with n hn
  have hnSub : U n = B n := Set.inter_eq_right.2
    ((euclideanBall_subset_euclideanBall (by positivity) hn).trans hs)
  change shrinkingBallAverage (fun y ↦ oneShellTensor z m j y i k) x.1 n =
    (volume (U n)).toReal⁻¹ * ∫ y in U n, oneShellTensor z m j y i k
  rw [hnSub, shrinkingBallAverage, setAverage_eq, smul_eq_mul, measureReal_def]

/-- Reflection of the input shell reflects its continuous Dirichlet response. -/
theorem one_shell_tensor_at_negate (z : Vec d) (m : ℤ) (j : ShellField d) (x : cube z m) :
    oneShellTensorAt z m (ShellField.negate j) x = -oneShellTensorAt z m j x := by
  ext i k
  let Q := cube z m
  have hQ := (Model.cube_isDomain z m).1
  let G (j' : ShellField d) (y : Vec d) :=
    shrinkingAverageLimit (fun t ↦ oneShellTensor z m j' t i k) y
  have hc (j' : ShellField d) : ContinuousOn (G j') Q :=
    continuousOn_iff_continuous_domRestrict.2 ((continuous_apply k).comp
      ((continuous_apply i).comp (one_shell_tensor_at_continuous_ae_eq z m j').1))
  have ha (j' : ShellField d) :
      G j' =ᵐ[volume.restrict Q] (fun y ↦ oneShellTensor z m j' y i k) := by
    filter_upwards [(one_shell_tensor_at_continuous_ae_eq z m j').2, ae_restrict_mem hQ.measurableSet]
      with y hy hyQ
    exact congrFun (congrFun (hy hyQ) i) k
  have hv : (fun y ↦ oneShellTensor z m (ShellField.negate j) y i k) =ᵐ[volume.restrict Q]
      fun y ↦ -oneShellTensor z m j y i k := by
    let D := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (oneShellSolution z m j (Pi.single k 1)))
    filter_upwards [Lp.coeFn_neg D] with y hy
    simp only [one_shell_tensor_entry, one_shell_solution_negate, map_neg, D] at *
    rw [hy, Pi.neg_apply, Pi.neg_apply]
  have hEq : G (ShellField.negate j) =ᵐ[volume.restrict Q] fun y ↦ -G j y :=
    (ha _).trans (hv.trans ((ha j).neg).symm)
  exact eqOn_of_continuousOn_of_ae_eq hQ (hc _) (hc _).neg hEq x.property

end AZCondensed
