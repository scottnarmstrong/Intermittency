module

public import IntermittentField.Inviscid.Limit.Uniform
public import IntermittentField.Inviscid.Scaling.Solution
import IntermittentField.Inviscid.Scaling.Average

/-!
# Scaling of the limit and of the oscillation (07:23–26, 07:111)

By `ivscale_solution`, `u^ν_m[ξ](x; ω) = 3^m u^{3^{-γm}ν}_0[ξ](3^{-m}x; T_mω)` for almost every `x ∈ □_m`, so the
essential supremum norms on `□_m` are `3^m` times those on `□_0`: for increments, for the oscillation, and for the
distance to a limit. All the bounds at general `m` follow from the case `m = 0` this way.
-/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.Fresh Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 DivergenceFormProcess.Form SpontaneousStochasticity
open scoped ENNReal Pointwise

namespace IntermittentField

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem ivlim_cube_smul (m : ℤ) :
    (3 : ℝ) ^ (-m) • cube (0 : Vec d) m = cube (0 : Vec d) 0 := by
  have h := zero_cube_dilation (d := d) 0 m
  rw [zero_add] at h
  rw [h, smul_smul, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, one_smul]

theorem ivlim_sol_aesm (m : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d) (ν : {v : ℝ // 0 < v}) :
    AEStronglyMeasurable (ivlim_sol m ξ ω ν) (volume.restrict (cube 0 m)) := by
  have hvd : Continuous fun x : Vec d ↦ vecDot ξ x := by unfold vecDot; fun_prop
  exact hvd.aestronglyMeasurable.add (Lp.aestronglyMeasurable _)

/-- (e.inv.scaling) for the representative `ivlim_sol`, almost everywhere on `□_m`. -/
theorem ivlim_sol_scale (M : ABKModel d) (hγ : 0 < M.gamma) {ω : ℤ → ShellField d}
    (hω : ω ∈ ivbridge_regEvent M) (m : ℤ) (ν : {v : ℝ // 0 < v}) (ξ : Vec d) :
    ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) m), ivlim_sol m ξ ω ν x =
      (3 : ℝ) ^ m * ivlim_sol 0 ξ (Shell.dilate M.gamma m ω) (ivscale_viscosity M.gamma m ν)
        ((3 : ℝ) ^ (-m) • x) := by
  have h := ivscale_solution M hγ hω 0 m ν ξ
  rw [zero_add] at h
  have hq := ivscale_quasiMeasurePreserving (d := d) (zpow_pos (by norm_num : (0 : ℝ) < 3) (-m)) (cube 0 m)
  rw [ivlim_cube_smul] at hq
  filter_upwards [hq.ae h] with x hx
  have h3 : (3 : ℝ) ^ m * (3 : ℝ) ^ (-m) = 1 := by
    rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
  change ivlim_sol 0 ξ (Shell.dilate M.gamma m ω) (ivscale_viscosity M.gamma m ν) ((3 : ℝ) ^ (-m) • x) =
    (3 : ℝ) ^ (-m) * ivlim_sol m ξ ω ν ((3 : ℝ) ^ m • (3 : ℝ) ^ (-m) • x) at hx
  rw [hx, smul_smul, h3, one_smul, ← mul_assoc, h3, one_mul]

omit [NeZero d] in
/-- The essential supremum on `□_m` of `3^m · G(3^{-m}x)` is at most `3^m` times that of `G` on `□_0`. -/
theorem ivlim_linf_scale_le (m : ℤ) {F G : Vec d → ℝ}
    (hG : AEStronglyMeasurable G (volume.restrict (cube 0 0)))
    (h : ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) m), F x = (3 : ℝ) ^ m * G ((3 : ℝ) ^ (-m) • x)) :
    eLpNorm F ⊤ (volume.restrict (cube 0 m)) ≤
      ENNReal.ofReal ((3 : ℝ) ^ m) * eLpNorm G ⊤ (volume.restrict (cube 0 0)) := by
  have hq := ivscale_quasiMeasurePreserving (d := d) (zpow_pos (by norm_num : (0 : ℝ) < 3) (-m)) (cube 0 m)
  rw [ivlim_cube_smul] at hq
  have h1 : eLpNorm F ⊤ (volume.restrict (cube 0 m)) =
      eLpNorm ((3 : ℝ) ^ m • fun x ↦ G ((3 : ℝ) ^ (-m) • x)) ⊤ (volume.restrict (cube 0 m)) :=
    eLpNorm_congr_ae (h.mono fun x hx ↦ hx)
  rw [h1, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_pos (zpow_pos (by norm_num) m)]
  gcongr
  rw [eLpNorm_exponent_top (f := fun x ↦ G ((3 : ℝ) ^ (-m) • x)) (hG.comp_quasiMeasurePreserving hq)]
  refine eLpNormEssSup_le_of_ae_enorm_bound ?_
  filter_upwards [hq.ae (enorm_ae_le_eLpNormEssSup G (volume.restrict (cube (0 : Vec d) 0)))] with x hx
  exact hx.trans eLpNormEssSup_le_eLpNorm_top

/-- The increment in the viscosity at scale `m` is at most `3^m` times the increment at scale `0` of the dilated sample
(at the rescaled viscosities). -/
theorem ivlim_diff_scale_le (M : ABKModel d) (hγ : 0 < M.gamma) {ω : ℤ → ShellField d}
    (hω : ω ∈ ivbridge_regEvent M) (m : ℤ) (ξ : Vec d) (t t' : {v : ℝ // 0 < v}) :
    eLpNorm (fun x ↦ ivlim_sol m ξ ω t x - ivlim_sol m ξ ω t' x) ⊤ (volume.restrict (cube 0 m)) ≤
      ENNReal.ofReal ((3 : ℝ) ^ m) * eLpNorm (fun y ↦ ivlim_sol 0 ξ (Shell.dilate M.gamma m ω)
        (ivscale_viscosity M.gamma m t) y - ivlim_sol 0 ξ (Shell.dilate M.gamma m ω)
        (ivscale_viscosity M.gamma m t') y) ⊤ (volume.restrict (cube 0 0)) := by
  refine ivlim_linf_scale_le m ((ivlim_sol_aesm 0 ξ _ _).sub (ivlim_sol_aesm 0 ξ _ _)) ?_
  filter_upwards [ivlim_sol_scale M hγ hω m t ξ, ivlim_sol_scale M hγ hω m t' ξ] with x h1 h2
  rw [h1, h2]; ring

/-- The oscillation at scale `m` is at most `3^m` times the oscillation at scale `0` of the dilated sample. -/
theorem ivlim_osc_scale_le (M : ABKModel d) (hγ : 0 < M.gamma) {ω : ℤ → ShellField d}
    (hω : ω ∈ ivbridge_regEvent M) (m : ℤ) (ξ : Vec d) (ν : ℝ) :
    ivlim_osc m ξ ω ν ≤ ENNReal.ofReal ((3 : ℝ) ^ m) *
      ivlim_osc 0 ξ (Shell.dilate M.gamma m ω) ((3 : ℝ) ^ (-M.gamma * (m : ℝ)) * ν) := by
  refine iSup₂_le fun t t' ↦ iSup_le fun ht ↦ (ivlim_diff_scale_le M hγ hω m ξ t t').trans ?_
  gcongr
  have hp : 0 ≤ (3 : ℝ) ^ (-M.gamma * (m : ℝ)) := Real.rpow_nonneg (by norm_num) _
  exact ivlim_le_osc ⟨mul_le_mul_of_nonneg_left ht.1 hp, mul_le_mul_of_nonneg_left ht.2 hp⟩

/-- The rescaling `ν ↦ 3^{-γk} ν` of viscosities maps `ν ↓ 0` to `ν ↓ 0`. -/
theorem ivlim_tendsto_viscosity (γ : ℝ) (k : ℤ) :
    Tendsto (ivscale_viscosity γ k) (comap Subtype.val (𝓝[>] (0 : ℝ))) (comap Subtype.val (𝓝[>] (0 : ℝ))) := by
  refine tendsto_comap_iff.mpr ?_
  have hv : Tendsto (Subtype.val : {v : ℝ // 0 < v} → ℝ) (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝[>] 0) :=
    tendsto_comap
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun v ↦ (ivscale_viscosity γ k v).2⟩
  change Tendsto (fun v : {v : ℝ // 0 < v} ↦ (3 : ℝ) ^ (-γ * (k : ℝ)) * v.1) _ (𝓝 0)
  simpa only [mul_zero] using (hv.mono_right nhdsWithin_le_nhds).const_mul ((3 : ℝ) ^ (-γ * (k : ℝ)))

/-- The inviscid limit at `m = 0` of the dilated sample gives the inviscid limit at scale `m`. -/
theorem ivlim_isInviscidLimit_scale (M : ABKModel d) (hγ : 0 < M.gamma) {ω : ℤ → ShellField d}
    (hω : ω ∈ ivbridge_regEvent M) (m : ℤ) {ξ : Vec d} {u : Vec d → ℝ}
    (hu : IsInviscidLimit 0 ξ (Shell.dilate M.gamma m ω) u) :
    IsInviscidLimit m ξ ω (fun x ↦ (3 : ℝ) ^ m * u ((3 : ℝ) ^ (-m) • x)) := by
  obtain ⟨hu1, hu2, hu3⟩ := ivlim_isInviscidLimit_iff.1 hu
  have hp : (0 : ℝ) < (3 : ℝ) ^ (-m) := zpow_pos (by norm_num) _
  have h3 : (3 : ℝ) ^ m * (3 : ℝ) ^ (-m) = 1 := by
    rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
  refine ivlim_isInviscidLimit_iff.2 ⟨continuous_const.mul (hu1.comp (continuous_const_smul _)), fun x hx ↦ ?_, ?_⟩
  · have hx' : (3 : ℝ) ^ (-m) • x ∉ cube (0 : Vec d) 0 := by
      rw [← ivlim_cube_smul m]
      exact fun h ↦ hx ((smul_mem_smul_set_iff₀ hp.ne' (cube (0 : Vec d) m) x).1 h)
    show (3 : ℝ) ^ m * u ((3 : ℝ) ^ (-m) • x) = _
    rw [hu2 _ hx', vecDot_smul_right, ← mul_assoc, h3, one_mul]
  · have hb := ENNReal.Tendsto.const_mul (hu3.comp (ivlim_tendsto_viscosity M.gamma m))
      (Or.inr (ENNReal.ofReal_ne_top (r := (3 : ℝ) ^ m)))
    rw [mul_zero] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun ν ↦ ?_)
    refine ivlim_linf_scale_le m ((ivlim_sol_aesm 0 ξ _ _).sub hu1.aestronglyMeasurable) ?_
    filter_upwards [ivlim_sol_scale M hγ hω m ν ξ] with x h1
    simp only [h1]; ring

end IntermittentField
