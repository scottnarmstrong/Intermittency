module

public import AZCondensed.Fresh.AppShell.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicGreen

/-! The scale-integrated mollification identity on an interior ball. -/

public section

open MeasureTheory Homogenization Filter Set
open AZCondensed.Fresh.RealMoment
open Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open scoped ENNReal ContDiff Topology Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ}

theorem continuousOn_shell_weighted_integral {A Y E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace A] [FirstCountableTopology A]
    [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure Y} {S : Set A} {K : Set Y}
    (hS : IsCompact S) (hK : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    {V : Y → ℝ} (hV : Integrable V μ) {F : A → Y → E}
    (hF : ContinuousOn (fun p : A × Y ↦ F p.1 p.2) (S ×ˢ K))
    (hFm : ∀ a ∈ S, AEStronglyMeasurable (F a) μ) :
    ContinuousOn (fun a ↦ ∫ y, V y • F a y ∂μ) S := by
  obtain ⟨B, hB⟩ := (hS.prod hK).exists_bound_of_continuousOn hF
  apply continuousOn_of_dominated (bound := fun y ↦ B * ‖V y‖)
  · exact fun a ha ↦ hV.aestronglyMeasurable.smul (hFm a ha)
  · intro a ha
    filter_upwards [hμ] with y hy
    rw [norm_smul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB (a, y) ⟨ha, hy⟩) (norm_nonneg _)
  · exact hV.norm.const_mul B
  · filter_upwards [hμ] with y hy
    exact continuousOn_const.smul (hF.comp ((continuous_id.prodMk continuous_const).continuousOn)
      (fun a ha ↦ ⟨ha, hy⟩))

theorem continuous_shell_grad_div_column (j : ShellField d) (e : Vec d) (i : Fin d) :
    Continuous (fun y ↦ ∑ k : Fin d, euclideanCoordSecondDeriv k i
      (fun t ↦ matVecMul (j t) e k) y) := by
  have hc (k : Fin d) : ContDiff ℝ 2 (fun t ↦ matVecMul (j t) e k) := by
    refine ContDiff.sum fun l _ ↦ ?_
    let L : Mat d →ₗ[ℝ] ℝ := Matrix.entryLinearMap ℝ ℝ k l
    exact (L.toContinuousLinearMap.contDiff.comp j.contDiff_two).mul contDiff_const
  refine continuous_finsetSum _ fun k _ ↦ ?_
  have hd := contDiff_euclideanCoordDeriv_of_contDiff_succ
    (n := 1) (by exact_mod_cast hc k) k
  exact (contDiff_euclideanCoordDeriv_of_contDiff_succ
    (n := 0) (by exact_mod_cast hd) i).continuous

variable [NeZero d]

/-- The order-zero mollification identity between two positive scales. -/
theorem one_shell_tensor_mollification_eq_integral (z : Vec d) (m : ℤ)
    (j : ShellField d) (e : Vec d) (i : Fin d) (x : Vec d)
    {ε b : ℝ} (hε : 0 < ε) (hεb : ε ≤ b)
    (hx : euclideanClosedBall x (b * (1 / 16)) ⊆ cube z m) :
    let φ := radialKernelScaled d (1 / 16)
    let ψ := radialMollifierPrimitive φ
    let V := fun y ↦ matVecMul (oneShellTensor z m j y) e i
    let F := fun y ↦ ∑ k : Fin d, euclideanCoordSecondDeriv k i
      (fun t ↦ matVecMul (j t) e k) y
    (∫ y in cube z m, V y * mollifierDilate φ ε (toEuc (x - y))) =
      (∫ y in cube z m, V y * mollifierDilate φ b (toEuc (x - y))) +
        ∫ r in ε..b, r * ∫ y in cube z m, F y * mollifierDilate ψ r (toEuc (x - y)) := by
  intro φ ψ V F
  let Q := cube z m
  let S := Icc ε b
  let T (r : ℝ) (y : Vec d) := mollifierDilate ψ r (toEuc (x - y))
  let C (r : ℝ) := ∫ y in Q, V y * mollifierDilate φ r (toEuc (x - y))
  let G (r : ℝ) := r * ∫ y in Q, F y * T r y
  have hψc : Continuous ψ := by
    have hφ : ContDiff ℝ ∞ φ := radialKernelScaled_contDiff d
    have hsφ : tsupport φ ⊆ Metric.ball 0 (1 / 8) :=
      (tsupport_radialKernelScaled_subset d (by norm_num : (0 : ℝ) < 1 / 16)).trans
        (Metric.closedBall_subset_ball (by norm_num))
    have h := (radial_mollifier_differentiation (Nat.pos_of_ne_zero (NeZero.ne d)) φ hφ hsφ
      (fun _ _ h ↦ radialKernelScaled_radial d h)
      (radialKernelScaled_integral_eq_one d (by norm_num : (0 : ℝ) < 1 / 16))).1
    exact continuous_iff_continuousAt.2 fun y ↦ (h y).hasFDerivAt.continuousAt
  have hQc := (Model.cube_isDomain z m).2.1.isCompact_closure
  have hQae : ∀ᵐ y ∂(volume.restrict Q), y ∈ closure Q :=
    ae_restrict_of_ae_restrict_of_subset subset_closure (ae_restrict_mem isClosed_closure.measurableSet)
  have hFi : IntegrableOn F Q := (continuous_shell_grad_div_column j e i).continuousOn.integrableOn_compact
    hQc |>.mono_set subset_closure
  have hT : ContinuousOn (fun p : ℝ × Vec d ↦ T p.1 p.2) (S ×ˢ closure Q) := by
    have hpos : ∀ p : ℝ × Vec d, p ∈ S ×ˢ closure Q → 0 < p.1 :=
      fun p hp ↦ hε.trans_le hp.1.1
    have hg : ContinuousOn (fun p : ℝ × Vec d ↦ p.1⁻¹) (S ×ˢ closure Q) :=
      continuous_fst.continuousOn.inv₀ (fun p hp ↦ (hpos p hp).ne')
    have harg : Continuous (fun p : ℝ × Vec d ↦ toEuc (x - p.2)) :=
      toEuc.continuous.comp (continuous_const.sub continuous_snd)
    change ContinuousOn (fun p : ℝ × Vec d ↦ p.1 ^ (-(d : ℤ)) *
      ψ (p.1⁻¹ • toEuc (x - p.2))) (S ×ˢ closure Q)
    simp only [zpow_neg, zpow_natCast, ← inv_pow]
    exact (hg.pow d).mul (hψc.comp_continuousOn (hg.smul harg.continuousOn))
  have hm (r : ℝ) : AEStronglyMeasurable (T r) (volume.restrict Q) := by
    have hy : Continuous (fun y : Vec d ↦ toEuc (x - y)) :=
      toEuc.continuous.comp (continuous_const.sub continuous_id)
    exact (continuous_const.mul (hψc.comp (hy.const_smul r⁻¹))).aestronglyMeasurable
  have hG : ContinuousOn G S :=
    continuous_id.continuousOn.mul
      (continuousOn_shell_weighted_integral isCompact_Icc hQc hQae hFi hT (fun r _ ↦ hm r))
  have hFTC : ∫ r in ε..b, -G r = C b - C ε := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro r hr
      rw [uIcc_of_le hεb] at hr
      have hr0 := hε.trans_le hr.1
      refine one_shell_tensor_hasDerivAt_mollification_of_support z m j e i x hr0 (fun y hy ↦ hx ?_)
      exact hy.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hr.2 (by norm_num)) 2)
    · exact hG.neg.intervalIntegrable_of_Icc hεb
  rw [intervalIntegral.integral_neg] at hFTC
  change C ε = C b + ∫ r in ε..b, G r
  linarith

end AZCondensed
