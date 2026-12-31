module

public import MatrixChaos.Composition.NvNoise.Version
import MatrixChaos.Fields.Smooth.GaussianVersion
import MatrixChaos.Fields.Smooth.SegmentIntegral
import MatrixChaos.Separable.Smooth.Version.Coordinate
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Smooth versions of isonormal evaluations of a family of profiles with time

Adapted from `Fields/Smooth/SmoothVersion` with a time parameter. A family `G a : ℝ≥0 → ℝ^d → H` of
profiles, indexed by a countable set with a derivative structure `next`, whose increments along
segments in `x` are the integrals of the `next`-profiles, has versions of `W (G a u x)` that are
continuous in `u`, smooth in `x`, with `∂_j (Z a) = Z (next j a)`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology ContDiff

namespace MatrixChaos.NvNoise

variable {Ω H ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : Measure Ω} {W : H → Ω → ℝ} {d : ℕ}

omit [InnerProductSpace ℝ H] in
theorem continuous_of_holder {G : ℝ≥0 → EuclideanSpace ℝ (Fin d) → H}
    (hG : ∀ Λ : ℝ≥0, ∃ C : ℝ≥0, ∀ u u' x x', u ≤ Λ → u' ≤ Λ → ‖x‖ ≤ Λ → ‖x'‖ ≤ Λ →
      ‖G u x - G u' x'‖ ^ 2 ≤ C * (|(u : ℝ) - u'| + ‖x - x'‖)) :
    Continuous fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => G p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨u, x⟩ => ?_
  obtain ⟨C, hC⟩ := hG (max (u + 1) (⌈‖x‖⌉₊ + 1))
  have hb : Tendsto (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      (C : ℝ) * (|(p.1 : ℝ) - u| + ‖p.2 - x‖)) (𝓝 (u, x)) (𝓝 0) := by
    have hc : Continuous fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
        (C : ℝ) * (|(p.1 : ℝ) - u| + ‖p.2 - x‖) := by fun_prop
    simpa using hc.tendsto (u, x)
  have h2 : Tendsto (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => ‖G p.1 p.2 - G u x‖ ^ 2)
      (𝓝 (u, x)) (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ hb
    have hn : ∀ᶠ p : ℝ≥0 × EuclideanSpace ℝ (Fin d) in 𝓝 (u, x),
        |(p.1 : ℝ) - u| < 1 ∧ ‖p.2 - x‖ < 1 := by
      have hc : Continuous fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
          (|(p.1 : ℝ) - u|, ‖p.2 - x‖) := by fun_prop
      exact (hc.continuousAt.eventually (isOpen_Iio.prod isOpen_Iio |>.mem_nhds
        (by simp : ((|((u : ℝ≥0) : ℝ) - u|, ‖x - x‖) : ℝ × ℝ) ∈ Iio (1 : ℝ) ×ˢ Iio (1 : ℝ)))).mono
          fun p hp => hp
    filter_upwards [hn] with p hp
    have hx1 : ‖p.2‖ ≤ ‖x‖ + 1 := by
      have := norm_le_insert' p.2 x
      linarith [hp.2]
    have hu1 : p.1 ≤ u + 1 := by
      have := (abs_lt.1 hp.1).2
      rw [← NNReal.coe_le_coe]
      push_cast
      linarith
    have hn : ‖x‖ + 1 ≤ ((max (u + 1) (⌈‖x‖⌉₊ + 1) : ℝ≥0) : ℝ) := by
      refine le_trans ?_ (le_max_right _ _ |> NNReal.coe_le_coe.2)
      push_cast
      linarith [Nat.le_ceil ‖x‖]
    exact hC p.1 u p.2 x (hu1.trans (le_max_left _ _)) ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _))
      (hx1.trans hn) ((le_add_of_nonneg_right zero_le_one).trans hn)
  have h1 : Tendsto (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => ‖G p.1 p.2 - G u x‖)
      (𝓝 (u, x)) (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using
      (Real.continuous_sqrt.tendsto 0).comp h2
  exact tendsto_iff_norm_sub_tendsto_zero.2 h1

/-- A countable family of profiles with segment integrals has versions that are continuous in
time, smooth in space, with `∂_j (Z a) = Z (next j a)` at every sample. -/
theorem exists_smooth_time_version [CompleteSpace H] [Countable ι] [IsProbabilityMeasure P]
    (hm : ∀ h, Measurable (W h)) (hW : IsGaussianProcess W P)
    (hmean : ∀ h, ∫ w, W h w ∂P = 0) (hcov : ∀ h k, ∫ w, W h w * W k w ∂P = ⟪h, k⟫_ℝ)
    (hlin : ∀ (a : ℝ) h k, W (a • h + k) =ᵐ[P] fun w => a * W h w + W k w)
    (next : Fin d → ι → ι) {G : ι → ℝ≥0 → EuclideanSpace ℝ (Fin d) → H}
    (hG : ∀ a, ∀ Λ : ℝ≥0, ∃ C : ℝ≥0, ∀ u u' x x', u ≤ Λ → u' ≤ Λ → ‖x‖ ≤ Λ → ‖x'‖ ≤ Λ →
      ‖G a u x - G a u' x'‖ ^ 2 ≤ C * (|(u : ℝ) - u'| + ‖x - x'‖))
    (hseg : ∀ a u x v, G a u (x + v) - G a u x =
      ∫ t in (0 : ℝ)..1, ∑ j, v j • G (next j a) u (x + t • v)) :
    ∃ Z : ι → ℝ≥0 → EuclideanSpace ℝ (Fin d) → Ω → ℝ,
      (∀ a u x, Measurable (Z a u x)) ∧ (∀ a u x, Z a u x =ᵐ[P] W (G a u x)) ∧
      (∀ a w x, Continuous fun u => Z a u x w) ∧
      (∀ a u w, ContDiff ℝ ∞ fun x => Z a u x w) ∧
      ∀ a u w x j, fderiv ℝ (fun y => Z a u y w) x (EuclideanSpace.single j 1) =
        Z (next j a) u x w := by
  classical
  let U := Fields.Smooth.isonormalToL2 hW hcov hlin
  have hU := Fields.Smooth.isonormalToL2_ae_eval hW hcov hlin
  choose Y hYm hYc hYa using fun a =>
    exists_continuous_version_time_space hm hW hmean hcov hlin (hG a)
  have hYj (a : ι) (u : ℝ≥0) : Measurable (Function.uncurry fun (x : EuclideanSpace ℝ (Fin d)) w =>
      Y a u x w) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun w => (hYc a w).comp (continuous_const.prodMk continuous_id)) fun x => hYm a u x
  let D (a : ι) (u : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (w : Ω) :=
    Smooth.spatialCoordinateDerivative (fun j => Y (next j a) u x w)
  have hDc (a : ι) (w : Ω) : Continuous fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => D a q.1 q.2 w :=
    Smooth.continuous_spatialCoordinateDerivative.comp (continuous_pi fun j => hYc (next j a) w)
  have hseg_ae (a : ι) (u : ℝ≥0) (x v : EuclideanSpace ℝ (Fin d)) : ∀ᵐ w ∂P,
      Y a u (x + v) w - Y a u x w = ∫ t in (0 : ℝ)..1, D a u (x + t • v) w v := by
    let g (t : ℝ) : H := ∑ j, v j • G (next j a) u (x + t • v)
    have hgc : Continuous g := continuous_finsetSum _ fun j _ =>
      continuous_const.smul ((continuous_of_holder (hG _)).comp
        (by fun_prop : Continuous fun t : ℝ => (u, x + t • v)))
    let f (t : ℝ) : Lp ℝ 2 P := U (g t)
    have hfc : Continuous f := U.continuous.comp hgc
    have hft : ∫ t in (0 : ℝ)..1, f t = U (G a u (x + v)) - U (G a u x) := by
      rw [← map_sub, hseg a u x v]
      exact U.toContinuousLinearMap.intervalIntegral_comp_comm (hgc.intervalIntegrable 0 1)
    have hfm : Integrable f (volume.restrict (Ioc (0 : ℝ) 1)) := (hfc.intervalIntegrable 0 1).1
    have hgm : Measurable (Function.uncurry fun (t : ℝ) w => D a u (x + t • v) w v) := by
      simp only [D, Smooth.spatialCoordinateDerivative_apply, smul_eq_mul]
      exact Finset.measurable_sum _ fun j _ => measurable_const.mul
        ((hYj (next j a) u).comp (show Measurable fun z : ℝ × Ω => (x + z.1 • v, z.2) by
          fun_prop))
    have hgf (t : ℝ) : (fun w => D a u (x + t • v) w v) =ᵐ[P] f t := by
      have he (j : Fin d) : ⇑(v j • U (G (next j a) u (x + t • v))) =ᵐ[P]
          fun w => v j * Y (next j a) u (x + t • v) w :=
        (Lp.coeFn_smul _ _).trans (((hU _).trans (hYa _ _ _).symm).mono fun _ h =>
          congrArg (v j * ·) h)
      simp only [f, g, map_sum, map_smul]
      refine ((Lp.coeFn_finsetSum _ _).trans ?_).symm
      filter_upwards [ae_all_iff.2 he] with w hw
      simp only [D, Smooth.spatialCoordinateDerivative_apply, smul_eq_mul]
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => hw j
    have heq := Fields.Smooth.ae_integral_l2_apply hfm hgm hgf
    rw [← intervalIntegral.integral_of_le zero_le_one, hft] at heq
    filter_upwards [hYa a u (x + v), hYa a u x, hU (G a u (x + v)), hU (G a u x),
      Lp.coeFn_sub (U (G a u (x + v))) (U (G a u x)), heq] with w h₁ h₂ h₃ h₄ h₅ h₆
    rw [intervalIntegral.integral_of_le zero_le_one, h₁, h₂, ← h₃, ← h₄]
    exact h₅.symm.trans h₆
  obtain ⟨s, hs, hsd⟩ := TopologicalSpace.exists_countable_dense
    (ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
  let : Countable s := hs.to_subtype
  let good (w : Ω) : Prop := ∀ (a : ι) (p : s), Y a p.1.1 (p.1.2.1 + p.1.2.2) w - Y a p.1.1 p.1.2.1 w =
    ∫ t in (0 : ℝ)..1, D a p.1.1 (p.1.2.1 + t • p.1.2.2) w p.1.2.2
  have hgood : ∀ᵐ w ∂P, good w := by
    simp only [good, ae_all_iff]
    exact fun a p => hseg_ae a _ _ _
  let bad := toMeasurable P {w | ¬ good w}
  have hbad : MeasurableSet bad := measurableSet_toMeasurable _ _
  have hab : ∀ᵐ w ∂P, w ∉ bad := by
    have hb0 : P bad = 0 := (measure_toMeasurable _).trans (ae_iff.mp hgood)
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hb0
  have hext (w : Ω) (hw : w ∉ bad) (a : ι) (u : ℝ≥0) (x v : EuclideanSpace ℝ (Fin d)) :
      Y a u (x + v) w - Y a u x w = ∫ t in (0 : ℝ)..1, D a u (x + t • v) w v := by
    have hw : good w := not_not.mp fun hb => hw (subset_toMeasurable _ _ hb)
    have hl : Continuous fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        Y a p.1 (p.2.1 + p.2.2) w - Y a p.1 p.2.1 w := by
      have := hYc a w
      fun_prop
    have hr : Continuous fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        ∫ t in (0 : ℝ)..1, D a p.1 (p.2.1 + t • p.2.2) w p.2.2 := by
      simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
        setIntegral_congr_set Ioc_ae_eq_Icc]
      refine continuous_parametric_integral_of_continuous ?_ isCompact_Icc
      have := hDc a w
      fun_prop
    exact (Set.EqOn.closure (fun p hp => hw a ⟨p, hp⟩) hl hr) (hsd (u, x, v))
  have hD (w : Ω) (hw : w ∉ bad) (a : ι) (u : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
      HasFDerivAt (fun y => Y a u y w) (D a u x w) x :=
    Fields.Smooth.hasFDerivAt_of_segment_integral
      ((hDc a w).comp (continuous_const.prodMk continuous_id)) (hext w hw a u) x
  have hpath (w : Ω) (hw : w ∉ bad) (n : ℕ) (u : ℝ≥0) (a : ι) :
      ContDiff ℝ n (fun x => Y a u x w) := by
    induction n generalizing a with
    | zero => exact contDiff_zero.mpr ((hYc a w).comp (continuous_const.prodMk continuous_id))
    | succ n ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      refine ⟨fun x => (hD w hw a u x).differentiableAt, fun h => ?_, ?_⟩
      · norm_cast at h
      · have heq : fderiv ℝ (fun x => Y a u x w) = fun x => D a u x w :=
          funext fun x => (hD w hw a u x).fderiv
        rw [heq]
        unfold D Smooth.spatialCoordinateDerivative
        exact ContDiff.sum fun j _ =>
          (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d)) ℝ
            (PiLp.proj 2 (fun _ : Fin d => ℝ) j)).contDiff.comp (ih (next j a))
  let Z (a : ι) (u : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (w : Ω) : ℝ :=
    if w ∈ bad then 0 else Y a u x w
  refine ⟨Z, fun a u x => ?_, fun a u x => ?_, fun a w x => ?_, fun a u w => ?_,
    fun a u w x j => ?_⟩
  · exact Measurable.ite hbad measurable_const (hYm a u x)
  · filter_upwards [hab, hYa a u x] with w hw he
    simpa only [Z, ite_eq_right hw] using he
  · by_cases hw : w ∈ bad
    · simpa only [Z, ite_eq_left hw] using (continuous_const : Continuous fun _ : ℝ≥0 => (0 : ℝ))
    · simp only [Z, ite_eq_right hw]
      exact (hYc a w).comp (continuous_id.prodMk continuous_const)
  · by_cases hw : w ∈ bad
    · simpa only [Z, ite_eq_left hw] using (contDiff_const (c := (0 : ℝ)) :
        ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℝ)))
    · simp only [Z, ite_eq_right hw]
      exact contDiff_infty.mpr fun n => hpath w hw n u a
  · by_cases hw : w ∈ bad
    · simp [Z, hw]
    · simp only [Z, ite_eq_right hw, (hD w hw a u x).fderiv, D, Smooth.spatialCoordinateDerivative_single]

end MatrixChaos.NvNoise
