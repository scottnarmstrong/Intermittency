module

public import MatrixChaos.Separable.Smooth.Version.Coordinate
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Common.Kolmogorov.Modification
import MatrixChaos.Fields.Smooth.SegmentIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Pathwise identification of coordinate jets

Continuous spatial versions are identified with their derivative candidates by
integrating the corresponding (L^2)-valued derivatives along segments.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal ContDiff Topology

namespace MatrixChaos.Smooth

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

omit [IsProbabilityMeasure P] in
private theorem norm_toLp_le_of_sq_integral {f : Ω → ℝ} (hf : MemLp f 2 P)
    {C : ℝ} (hC : 0 ≤ C) (h : (integral P (fun w => f w ^ 2)) ≤ C) :
    ‖hf.toLp f‖ ≤ Real.sqrt C := by
  apply (Real.le_sqrt (norm_nonneg _) hC).2
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact (integral_congr_ae (hf.coeFn_toLp.mono fun w he => by
    simp only [he, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])).le.trans h

omit [IsProbabilityMeasure P] in
private theorem continuous_toLp_of_spatial_bound {Y : Space d → Ω → ℝ}
    (hm : ∀ x, MemLp (Y x) 2 P) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x v, (integral P (fun w => (Y (x + v) w - Y x w) ^ 2)) ≤ C * ‖v‖ ^ 2) :
    Continuous fun x => (hm x).toLp (Y x) := by
  apply (show LipschitzWith ⟨Real.sqrt C, Real.sqrt_nonneg C⟩
      (fun x => (hm x).toLp (Y x)) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← MemLp.toLp_sub]
  have hb := h y (x - y)
  rw [show y + (x - y) = x by abel] at hb
  refine (norm_toLp_le_of_sq_integral _ (by positivity) hb).trans_eq ?_
  rw [Real.sqrt_mul hC, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rfl

omit [IsProbabilityMeasure P] in
private theorem hasDerivAt_toLp_of_diffQuot {Y Z : Space d → Ω → ℝ} (e : Fin d)
    (hm : ∀ x, MemLp (Y x) 2 P) (hm' : ∀ x, MemLp (Z x) 2 P)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x (s : ℝ), s ≠ 0 → |s| ≤ 1 →
      (integral P (fun w => (s⁻¹ * (Y (x + s • EuclideanSpace.single e 1) w - Y x w) - Z x w) ^ 2)) ≤
        C * |s| ^ 2) (x : Space d) (r : ℝ) :
    HasDerivAt (fun s : ℝ => (hm (x + s • EuclideanSpace.single e 1)).toLp _)
      ((hm' (x + r • EuclideanSpace.single e 1)).toLp _) r := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  let y := x + r • EuclideanSpace.single e (1 : ℝ)
  have he (s : ℝ) : x + (r + s) • EuclideanSpace.single e (1 : ℝ) =
      y + s • EuclideanSpace.single e 1 := by rw [add_smul, add_assoc]
  have hb : ∀ᶠ s in 𝓝[≠] (0 : ℝ), s ≠ 0 ∧ |s| ≤ 1 := by
    have hn : ∀ᶠ s in 𝓝[≠] (0 : ℝ), s ≠ 0 := self_mem_nhdsWithin
    refine hn.and (eventually_nhdsWithin_of_eventually_nhds ?_)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with s hs
    exact (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hs : |s| < 1).le
  have hu : Tendsto (fun s : ℝ => Real.sqrt C * |s|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa using (by fun_prop : Continuous fun s : ℝ => Real.sqrt C * |s|).continuousAt (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun _ => norm_nonneg _) (hb.mono fun s hs => ?_)
  rw [he, ← MemLp.toLp_sub, ← MemLp.toLp_const_smul, ← MemLp.toLp_sub]
  have hh := norm_toLp_le_of_sq_integral
    ((((hm (y + s • EuclideanSpace.single e 1)).sub (hm y)).const_mul s⁻¹).sub (hm' y))
    (by positivity) (h y s hs.1 hs.2)
  simpa only [y, Pi.smul_def, smul_eq_mul, Real.sqrt_mul hC,
    Real.sqrt_sq_eq_abs, abs_abs] using hh

omit [IsProbabilityMeasure P] in
private theorem exists_continuous_spatial_rep {Y : Space d → Ω → ℝ}
    (hm : ∀ x, MemLp (Y x) 2 P) {q C : ℝ} (hq : 0 < q) (hqd : (d : ℝ) < q)
    (hC : 0 ≤ C) (h : ∀ x v, Integrable (fun w => |Y (x + v) w - Y x w| ^ q) P ∧
      (integral P (fun w => |Y (x + v) w - Y x w| ^ q)) ≤ C * ‖v‖ ^ q) :
    ∃ Z : Space d → Ω → ℝ, Measurable (Function.uncurry fun w x => Z x w) ∧
      (∀ w, Continuous fun x => Z x w) ∧ ∀ x, Z x =ᵐ[P] Y x := by
  let Z (x : Space d) := (hm x).aemeasurable.mk (Y x)
  have hZ (x) : Y x =ᵐ[P] Z x := (hm x).aemeasurable.ae_eq_mk
  let K : ℝ≥0 := ⟨C, hC⟩
  have hb (x y : Space d) :
      (lintegral P (fun w => ‖Z x w - Z y w‖ₑ ^ q)) ≤ (K : ℝ≥0∞) * edist x y ^ q := by
    obtain ⟨hi, hI⟩ := h y (x - y)
    have he : y + (x - y) = x := by abel
    rw [he] at hi hI
    rw [lintegral_congr_ae (g := fun w => ENNReal.ofReal (|Y x w - Y y w| ^ q)) ?_,
      ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => by positivity),
      edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
    · change ENNReal.ofReal _ ≤ ENNReal.ofReal C * ENNReal.ofReal _
      rw [← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal hI
    · filter_upwards [hZ x, hZ y] with w hx hy
      rw [← hx, ← hy, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le,
        Real.norm_eq_abs]
  obtain ⟨W, hWm, hWc, hWa⟩ := Kolmogorov.exists_continuous_modification_euclidean
    (fun x => (hm x).aemeasurable.measurable_mk) hq hqd (fun _ => ⟨_, fun x _ y _ => hb x y⟩)
  exact ⟨W, hWm, hWc, fun x => (hWa x).trans (hZ x).symm⟩

private theorem ae_spatial_segment {F : Space d → Lp ℝ 2 P}
    {A : Space d → Space d →L[ℝ] Lp ℝ 2 P} (hAc : Continuous A)
    (hF : ∀ x, HasFDerivAt F (A x) x)
    {Y : Space d → Ω → ℝ} {D : Space d → Ω → Space d →L[ℝ] ℝ}
    (hY : ∀ x, Y x =ᵐ[P] F x)
    (hDm : ∀ v, Measurable (Function.uncurry fun x w => D x w v))
    (hDa : ∀ x v, (fun w => D x w v) =ᵐ[P] A x v) (x v : Space d) :
    ∀ᵐ w ∂P, Y (x + v) w - Y x w = ∫ t in (0 : ℝ)..1, D (x + t • v) w v := by
  let f (t : ℝ) := A (x + t • v) v
  have hfc : Continuous f :=
    (hAc.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hft : (∫ t in (0 : ℝ)..1, f t) = F (x + v) - F x := by
    have hg (t : ℝ) : HasDerivAt (fun s : ℝ => F (x + s • v)) (f t) t :=
      (hF _).comp_hasDerivAt t ((hasDerivAt_id t).smul_const v |>.const_add x) |>.congr_deriv
        (by simp [f])
    simpa only [zero_smul, one_smul, add_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
        (fun t _ => hg t) (hfc.intervalIntegrable _ _)
  have hfi : Integrable f (volume.restrict (Ioc (0 : ℝ) 1)) := (hfc.intervalIntegrable 0 1).1
  have heq := Fields.Smooth.ae_integral_l2_apply
    (g := fun t w => D (x + t • v) w v) hfi
    ((hDm v).comp (show Measurable (fun z : ℝ × Ω => (x + z.1 • v, z.2)) by fun_prop))
    (fun t => hDa (x + t • v) v)
  rw [← intervalIntegral.integral_of_le zero_le_one, hft] at heq
  filter_upwards [hY (x + v), hY x, Lp.coeFn_sub (F (x + v)) (F x), heq]
    with w h₁ h₂ h₃ h₄
  rw [intervalIntegral.integral_of_le zero_le_one, h₁, h₂]
  exact h₃.symm.trans h₄

private theorem spatial_segment_of_dense
    {Y : Space d → ℝ} {D : Space d → Space d →L[ℝ] ℝ} (hY : Continuous Y) (hD : Continuous D)
    {s : Set (Space d × Space d)} (hs : Dense s)
    (h : ∀ p : s, Y (p.1.1 + p.1.2) - Y p.1.1 =
      ∫ t in (0 : ℝ)..1, D (p.1.1 + t • p.1.2) p.1.2) :
    ∀ x v, Y (x + v) - Y x = ∫ t in (0 : ℝ)..1, D (x + t • v) v := by
  have hleft : Continuous (fun p : Space d × Space d => Y (p.1 + p.2) - Y p.1) :=
    (hY.comp (continuous_fst.add continuous_snd)).sub (hY.comp continuous_fst)
  have hright : Continuous (fun p : Space d × Space d =>
      ∫ t in (0 : ℝ)..1, D (p.1 + t • p.2) p.2) := by
    simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      setIntegral_congr_set Ioc_ae_eq_Icc]
    refine continuous_parametric_integral_of_continuous ?_ isCompact_Icc
    exact (hD.comp (continuous_fst.fst.add (continuous_snd.smul continuous_fst.snd))).clm_apply
      continuous_fst.snd
  intro x v
  exact (Set.EqOn.closure (fun p hp => h ⟨p, hp⟩) hleft hright) (hs (x, v))

/-- The spatial continuous modifications of a countable family of (L^2) jets can
be chosen to satisfy the derivative identities at every sample. -/
theorem exists_spatialSmoothJets {ι : Type*} [Countable ι]
    (next : Fin d → ι → ι) (Y : ι → EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (hm : ∀ i x, MemLp (Y i x) 2 P)
    {q : ℝ} (hq : 0 < q) (hqd : (d : ℝ) < q)
    (hincr : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ x v,
      Integrable (fun w => |Y i (x + v) w - Y i x w| ^ q) P ∧
      (integral P (fun w => |Y i (x + v) w - Y i x w| ^ q)) ≤ C * ‖v‖ ^ q)
    (hsq : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ x v,
      (integral P (fun w => (Y i (x + v) w - Y i x w) ^ 2)) ≤ C * ‖v‖ ^ 2)
    (hdiff : ∀ i e, ∃ C : ℝ, 0 ≤ C ∧ ∀ x (s : ℝ), s ≠ 0 → |s| ≤ 1 →
      (integral P (fun w => (s⁻¹ * (Y i (x + s • EuclideanSpace.single e 1) w - Y i x w) - Y (next e i) x w) ^ 2))
        ≤ C * |s| ^ 2) :
    ∃ Z : ι → EuclideanSpace ℝ (Fin d) → Ω → ℝ,
      (∀ i, Measurable (Function.uncurry fun w x => Z i x w)) ∧ (∀ i x, Z i x =ᵐ[P] Y i x) ∧
      (∀ i w, ContDiff ℝ ∞ fun x => Z i x w) ∧
      ∀ i w x e, fderiv ℝ (fun y => Z i y w) x (EuclideanSpace.single e 1) = Z (next e i) x w := by
  classical
  let F (i : ι) (x : Space d) := (hm i x).toLp (Y i x)
  have hFc (i : ι) : Continuous (F i) := by
    obtain ⟨C, hC, h⟩ := hsq i
    exact continuous_toLp_of_spatial_bound (hm i) hC h
  let A (i : ι) (x : Space d) := spatialCoordinateDerivative (fun e => F (next e i) x)
  have hAc (i : ι) : Continuous (A i) :=
    continuous_spatialCoordinateDerivative.comp (continuous_pi fun e => hFc (next e i))
  have hF (i : ι) (x : Space d) : HasFDerivAt (F i) (A i x) x := by
    refine hasFDerivAt_of_coordinateLines (fun e => hFc (next e i)) (fun y e r => ?_) x
    obtain ⟨C, hC, h⟩ := hdiff i e
    exact hasDerivAt_toLp_of_diffQuot e (hm i) (hm (next e i)) hC h y r
  have hw (i : ι) : ∃ W : Space d → Ω → ℝ, Measurable (Function.uncurry fun w x => W x w) ∧
      (∀ w, Continuous fun x => W x w) ∧ ∀ x, W x =ᵐ[P] Y i x := by
    obtain ⟨C, hC, h⟩ := hincr i
    exact exists_continuous_spatial_rep (hm i) hq hqd hC h
  choose W hWm hWc hWa using hw
  have hWF (i : ι) (x : Space d) : W i x =ᵐ[P] F i x :=
    (hWa i x).trans (hm i x).coeFn_toLp.symm
  let D (i : ι) (x : Space d) (w : Ω) := spatialCoordinateDerivative (fun e => W (next e i) x w)
  have hDc (i : ι) (w : Ω) : Continuous fun x => D i x w :=
    continuous_spatialCoordinateDerivative.comp (continuous_pi fun e => hWc (next e i) w)
  have hDa (i : ι) (x v : Space d) : (fun w => D i x w v) =ᵐ[P] A i x v := by
    simp only [D, A, spatialCoordinateDerivative_apply]
    have he (e : Fin d) : ⇑(v e • F (next e i) x) =ᵐ[P] fun w => v e * W (next e i) x w :=
      (Lp.coeFn_smul _ _).trans ((hWF (next e i) x).symm.mono fun _ eq => congrArg (v e * ·) eq)
    refine ((Lp.coeFn_finsetSum _ _).trans ?_).symm
    filter_upwards [ae_all_iff.2 he] with w hw
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun e _ => hw e
  have hDm (i : ι) (v : Space d) : Measurable (Function.uncurry fun x w => D i x w v) := by
    simp only [D, spatialCoordinateDerivative_apply, smul_eq_mul]
    exact Finset.measurable_sum _ fun e _ =>
      measurable_const.mul ((hWm (next e i)).comp measurable_swap)
  obtain ⟨s, hs, hsd⟩ := TopologicalSpace.exists_countable_dense (Space d × Space d)
  let : Countable s := hs.to_subtype
  let good (w : Ω) : Prop := ∀ (i : ι) (p : s),
    W i (p.1.1 + p.1.2) w - W i p.1.1 w = ∫ t in (0 : ℝ)..1, D i (p.1.1 + t • p.1.2) w p.1.2
  have hgood : ∀ᵐ w ∂P, good w := by
    simp only [good, ae_all_iff]
    exact fun i p => ae_spatial_segment (hAc i) (hF i) (hWF i) (hDm i) (hDa i) p.1.1 p.1.2
  let bad := toMeasurable P {w | ¬ good w}
  have hbad : MeasurableSet bad := measurableSet_toMeasurable _ _
  have hab : ∀ᵐ w ∂P, w ∉ bad := by
    have hb0 : P bad = 0 := (measure_toMeasurable _).trans (ae_iff.mp hgood)
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hb0
  have hD (w : Ω) (hw : w ∉ bad) (i : ι) (x : Space d) :
      HasFDerivAt (fun y => W i y w) (D i x w) x := by
    have hw : good w := not_not.mp fun hb => hw (subset_toMeasurable _ _ hb)
    exact Fields.Smooth.hasFDerivAt_of_segment_integral (hDc i w)
      (spatial_segment_of_dense (hWc i w) (hDc i w) hsd (hw i)) x
  have hpath (w : Ω) (hw : w ∉ bad) (n : ℕ) (i : ι) :
      ContDiff ℝ n (fun x => W i x w) := by
    induction n generalizing i with
    | zero => exact contDiff_zero.mpr (hWc i w)
    | succ n ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      refine ⟨fun x => (hD w hw i x).differentiableAt, fun h => ?_, ?_⟩
      · norm_cast at h
      · have heq : fderiv ℝ (fun x => W i x w) = fun x => D i x w :=
          funext fun x => (hD w hw i x).fderiv
        rw [heq]
        unfold D spatialCoordinateDerivative
        exact ContDiff.sum fun e _ =>
          (ContinuousLinearMap.smulRightL ℝ (Space d) ℝ
            (PiLp.proj 2 (fun _ : Fin d => ℝ) e)).contDiff.comp (ih (next e i))
  let Z (i : ι) (x : Space d) (w : Ω) := if w ∈ bad then 0 else W i x w
  refine ⟨Z, fun i => Measurable.ite (hbad.preimage measurable_fst) measurable_const (hWm i),
    fun i x => ?_, fun i w => ?_, fun i w x e => ?_⟩
  · filter_upwards [hab, hWa i x] with w hw he
    simpa only [Z, ite_eq_right hw] using he
  · by_cases hw : w ∈ bad
    · simpa only [Z, ite_eq_left hw] using (contDiff_const (c := (0 : ℝ)) :
        ContDiff ℝ ∞ (fun _ : Space d => (0 : ℝ)))
    · simp only [Z, ite_eq_right hw]
      exact contDiff_infty.mpr fun n => hpath w hw n i
  · by_cases hw : w ∈ bad
    · simp [Z, hw]
    · simp only [Z, ite_eq_right hw, (hD w hw i x).fderiv, D, spatialCoordinateDerivative_single]

end MatrixChaos.Smooth
