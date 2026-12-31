module

public import AZCondensed.Fresh.AppShell.Convolution
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Change of variables and the local approximate identity for the radial shell kernel.
Adapted from `AnomalousScaling/Prelim/ShellLocal/Interior.lean`. -/

public section

open MeasureTheory Homogenization Filter Set
open AZCondensed.Fresh.RealMoment
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open scoped ENNReal ContDiff Topology

namespace AZCondensed

variable {d : ℕ}

/-- Change variables in a convolution with a dilated radial kernel. -/
theorem integral_shell_dilated_kernel (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : Vec d → ℝ) (x : Vec d) {r : ℝ} (hr : 0 < r) :
    (∫ y, F y * mollifierDilate K r (toEuc (x - y))) =
      ∫ y, F (x - r • y) * K (toEuc y) := by
  let G (y : Vec d) := F y * mollifierDilate K r (toEuc (x - y))
  have hs : (∫ y, G y) = ∫ y, G (x - y) := by
    have h := (integral_sub_right_eq_self (fun y ↦ G (-y)) x).trans (integral_neg_eq_self G volume)
    simpa only [neg_sub] using h.symm
  let H (y : Vec d) := F (x - r • y) * K (toEuc y)
  have he (y : Vec d) : G (x - y) = r ^ (-(d : ℤ)) * H (r⁻¹ • y) := by
    simp only [G, H, sub_sub_cancel, mollifierDilate, smul_inv_smul₀ hr.ne', map_smul]
    ring
  calc
    _ = ∫ y, G (x - y) := hs
    _ = _ := by
      simp only [he]
      rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume H hr.le,
        Module.finrank_fin_fun, smul_eq_mul, ← mul_assoc, zpow_neg, zpow_natCast,
        inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

private theorem shell_radial_kernel_bound (d : ℕ) :
    ∃ B ≥ 0, ∀ v, |radialKernelScaled d (1 / 16) v| ≤ B := by
  let φ := radialKernelScaled d (1 / 16)
  have hc : Continuous φ := radialKernelScaled_continuous d
  have hk := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 16)
  obtain ⟨B, hB⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun v ↦ ?_⟩
  by_cases hv : v ∈ Metric.closedBall 0 (1 / 16)
  · exact (hB v hv).trans (le_max_left _ _)
  · have h : 1 / 16 ≤ ‖v‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hv
      exact hv.le
    rw [radialKernelScaled_eq_zero_of_le_norm d (by norm_num) h, abs_zero]
    exact le_max_right _ _

/-- Dilations of the unit-mass radial kernel converge at almost every
Lebesgue point of a locally integrable field. -/
theorem ae_tendsto_shell_mollification {F : Vec d → ℝ} (hF : LocallyIntegrable F volume) :
    ∀ᵐ x : Vec d, Tendsto (fun r : ℝ ↦
      ∫ y, F y * mollifierDilate (radialKernelScaled d (1 / 16)) r (toEuc (x - y)))
      (𝓝[>] 0) (𝓝 (F x)) := by
  obtain ⟨B, _, hB⟩ := shell_radial_kernel_bound d
  let φ := radialKernelScaled d (1 / 16)
  have hmass : (∫ y : Vec d, φ (toEuc y)) = 1 := by
    have h := (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Vec d)).measurableEmbedding φ
    exact h.trans (radialKernelScaled_integral_eq_one d (by norm_num : (0 : ℝ) < 1 / 16))
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (volume : Measure (Vec d))
    hF 1] with x hx
  let K (r : ℝ) (y : Vec d) := mollifierDilate φ r (toEuc (x - y))
  have hav := hx (l := 𝓝[>] (0 : ℝ)) (fun _ => x) id tendsto_id
    (by filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s) using
      Metric.mem_closedBall_self (by simpa only [id_eq, one_mul] using hs.le))
  simp only [id_eq] at hav
  simp_rw [mul_comm (F _), ← smul_eq_mul]
  apply tendsto_integral_smul_of_tendsto_average_norm_sub (g := K) (B * 2 ^ d) hav
  · exact .of_forall fun r ↦ hF.integrableOn_isCompact (isCompact_closedBall x r)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [← hmass]
    simpa only [one_mul] using (integral_shell_dilated_kernel φ (fun _ ↦ 1) x hr).symm
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) y hy
    have hs : ‖r⁻¹ • toEuc (x - y)‖ < 1 / 16 := by
      by_contra hn
      apply hy
      change r ^ (-(d : ℤ)) * φ (r⁻¹ • toEuc (x - y)) = 0
      rw [show φ (r⁻¹ • toEuc (x - y)) = 0 from
        radialKernelScaled_eq_zero_of_le_norm d (by norm_num) (le_of_not_gt hn), mul_zero]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), ← div_eq_inv_mul,
      div_lt_iff₀ hr] at hs
    rw [Metric.mem_closedBall, dist_comm y x, dist_eq_norm]
    exact (norm_le_norm_toEuc (x - y)).trans ((hs.trans (by linarith)).le)
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) y
    have hvol : volume.real (Metric.closedBall x r) = 2 ^ d * r ^ d := by
      rw [measureReal_def, Real.volume_pi_closedBall x hr.le, ENNReal.toReal_ofReal (by positivity),
        Fintype.card_fin, mul_pow]
    change |r ^ (-(d : ℤ)) * φ (r⁻¹ • toEuc (x - y))| ≤ _
    rw [hvol, abs_mul, abs_of_nonneg (zpow_nonneg hr.le _), zpow_neg, zpow_natCast]
    have h := mul_le_mul_of_nonneg_left (hB (r⁻¹ • toEuc (x - y))) (by positivity : 0 ≤ (r ^ d)⁻¹)
    convert h using 1
    field_simp

end AZCondensed
