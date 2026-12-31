module

public import IntermittentField.Inviscid.Selection.Interp
public import IntermittentField.Inviscid.Selection.Increment
public import IntermittentField.Inviscid.Selection.Moment

/-!
# The sup norm of an increment in the viscosity (07:101–104)

For `0 < s ≤ t` let `w = u^t - u^s ∈ H¹₀(D)`. If `v₁, v₂` are continuous representatives of `u^t, u^s` which are
`ϑ`-Hölder on `D̄` with constants `K₁, K₂`, then (e.inv.interpolation) and the bound
`‖w‖_{L¹(D)} ≤ ∫_s^t ‖u̇^τ‖_{L¹(D)} dτ` give, for every `r ∈ (0, 1]`,
`‖w‖_{L^∞(D)} ≤ C(d) (r^{-d} ∫_s^t ‖u̇^τ‖_{L¹(D)} dτ + r^ϑ (K₁ + K₂))`.
-/

public section

open MeasureTheory AnomalousScaling Homogenization DivergenceFormProcess.Form Set
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- The `L^∞(D)` norm of an element of `H¹₀(D)`. -/
@[expose] noncomputable def ivselA_linf (f : ZeroTraceSobolev (cube (0 : Vec d) 0)) : ℝ≥0∞ :=
  eLpNorm (ZeroTraceSobolev.toL2 f) ⊤ (volume.restrict (cube (0 : Vec d) 0))

/-- Continuous representatives of `u^t` and `u^s` that are `ϑ`-Hölder on `D̄` bound the sup norm of the increment. -/
theorem ivselA_linf_le (e : Vec d) (ω : ℤ → ShellField d) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    {ϑ r K₁ K₂ : ℝ} (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    {v₁ v₂ : Vec d → ℝ}
    (hc₁ : ContinuousOn v₁ (closure (cube (0 : Vec d) 0))) (hc₂ : ContinuousOn v₂ (closure (cube (0 : Vec d) 0)))
    (ha₁ : v₁ =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      fun x ↦ vecDot e x + ZeroTraceSobolev.toL2 (ivderiv_w e ω t) x)
    (ha₂ : v₂ =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      fun x ↦ vecDot e x + ZeroTraceSobolev.toL2 (ivderiv_w e ω s) x)
    (hH₁ : ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ y ∈ closure (cube (0 : Vec d) 0),
      |v₁ x - v₁ y| ≤ K₁ * euclideanDist x y ^ ϑ)
    (hH₂ : ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ y ∈ closure (cube (0 : Vec d) 0),
      |v₂ x - v₂ y| ≤ K₂ * euclideanDist x y ^ ϑ) :
    ivselA_linf (ivderiv_w e ω t - ivderiv_w e ω s) ≤
      ENNReal.ofReal (2 ^ d * d * ((r ^ d)⁻¹ * (∫ τ in s..t, ivderiv_L1 e ω τ) + r ^ ϑ * (K₁ + K₂))) := by
  set D := cube (0 : Vec d) 0
  have hae : (fun x ↦ v₁ x - v₂ x) =ᵐ[volume.restrict D]
      ZeroTraceSobolev.toL2 (ivderiv_w e ω t - ivderiv_w e ω s) := by
    filter_upwards [ha₁, ha₂, Lp.coeFn_sub (ZeroTraceSobolev.toL2 (ivderiv_w e ω t))
      (ZeroTraceSobolev.toL2 (ivderiv_w e ω s))] with x h1 h2 h3
    rw [map_sub, h3, Pi.sub_apply, h1, h2]
    ring
  have hI : ∫ x in D, |v₁ x - v₂ x| ≤ ∫ τ in s..t, ivderiv_L1 e ω τ :=
    (integral_congr_ae (by filter_upwards [hae] with x hx; rw [hx])).trans_le
      (ivselA_increment_L1 e ω hs hst)
  have hI0 : 0 ≤ ∫ x in D, |v₁ x - v₂ x| :=
    setIntegral_nonneg (cube_isDomain (0 : Vec d) 0).1.measurableSet fun _ _ ↦ abs_nonneg _
  have hb : ∀ x ∈ D, |v₁ x - v₂ x| ≤ 2 ^ d * d * ((r ^ d)⁻¹ * (∫ τ in s..t, ivderiv_L1 e ω τ) +
      r ^ ϑ * (K₁ + K₂)) := fun x hx ↦ by
    refine (ivselA_interp hϑ hϑ1 hr hr1 (add_nonneg hK₁ hK₂) (w := fun x ↦ v₁ x - v₂ x) (hc₁.sub hc₂)
      (fun x hx y hy ↦ ?_) (subset_closure hx)).trans ?_
    · calc |v₁ x - v₂ x - (v₁ y - v₂ y)| = |(v₁ x - v₁ y) - (v₂ x - v₂ y)| := by ring_nf
        _ ≤ |v₁ x - v₁ y| + |v₂ x - v₂ y| := abs_sub _ _
        _ ≤ _ := by linarith only [hH₁ x hx y hy, hH₂ x hx y hy]
    · gcongr
  unfold ivselA_linf
  rw [eLpNorm_congr_ae hae.symm, eLpNorm_exponent_top ((Lp.aestronglyMeasurable _).congr hae.symm)]
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [ae_restrict_mem (cube_isDomain (0 : Vec d) 0).1.measurableSet] with x hx
  simpa only [Real.norm_eq_abs] using hb x hx

/-- The sup norm of the difference of two solutions (as functions) is that of the difference of the zero-trace
parts. -/
theorem ivselA_eLpNorm_diff (e : Vec d) (ω : ℤ → ShellField d) (ν μ : {v : ℝ // 0 < v}) :
    eLpNorm (fun x ↦ TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
        (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) e 0 x -
      TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField μ.1 0 ω)
        (coeffField_isUniformlyElliptic μ.2 0 ω (cube_isDomain 0 0).2.1) e 0 x) ⊤
      (volume.restrict (cube (0 : Vec d) 0)) = ivselA_linf (ivderiv_w e ω ν.1 - ivderiv_w e ω μ.1) := by
  unfold ivselA_linf
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (ZeroTraceSobolev.toL2 (ivderiv_w e ω ν.1))
    (ZeroTraceSobolev.toL2 (ivderiv_w e ω μ.1))] with x h
  rw [map_sub, h, Pi.sub_apply, ivselA_solutionFun_eq, ivselA_solutionFun_eq]
  ring

/-- `∫_μ^ν ‖u̇^τ‖_{L¹} dτ` as a lower integral over `(0, ν]`. -/
theorem ivselA_ofReal_integral_le (e : Vec d) (ω : ℤ → ShellField d) {μ ν : ℝ} (hμ : 0 < μ) (hμν : μ ≤ ν) :
    ENNReal.ofReal (∫ τ in μ..ν, ivderiv_L1 e ω τ) ≤ ∫⁻ t in Ioc 0 ν, ENNReal.ofReal (ivderiv_L1 e ω t) := by
  have hc : ContinuousOn (ivderiv_L1 e ω) (Icc μ ν) :=
    (ivselA_continuousOn_L1 e ω).mono fun t ht ↦ hμ.trans_le ht.1
  rw [intervalIntegral.integral_of_le hμν, ofReal_integral_eq_lintegral_ofReal
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (Filter.Eventually.of_forall (ivderiv_L1_nonneg e ω))]
  exact lintegral_mono_set (Ioc_subset_Ioc_left hμ.le)

end IntermittentField
