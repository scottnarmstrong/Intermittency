module

public import MatrixChaos.Separable.Smooth.Version.Coordinate
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.AEMeasurable
import MatrixChaos.Fields.Smooth.SegmentIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Compatibility of continuous spatial jets

A countable dense set of times suffices to identify the segment integrals.
Their continuity in time then gives the spatial derivative identities at
every time on the same full-measure event.
-/

public section

open MeasureTheory Set
open scoped NNReal ContDiff

namespace MatrixChaos.Smooth

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ι : Type*} {next : Fin d → ι → ι}

/-- A linear derivative is determined by its values on the spatial coordinate vectors. -/
theorem eq_spatialCoordinateDerivative_of_apply_single
    {L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {a : Fin d → ℝ}
    (h : ∀ i, L (EuclideanSpace.single i 1) = a i) :
    L = spatialCoordinateDerivative a := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext
  intro i
  simpa only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, spatialCoordinateDerivative_single] using h i

omit [MeasurableSpace Ω] in
private theorem segment_identity_at_all_times
    {W : ι → ℝ≥0 → Space d → Ω → ℝ} {F : ι → ℝ≥0 → Space d → Ω → ℝ}
    (hWc : ∀ i w, Continuous fun p : ℝ≥0 × Space d => W i p.1 p.2 w)
    (hFs : ∀ i t w, ContDiff ℝ ∞ fun x => F i t x w)
    (hFd : ∀ i t w x e, fderiv ℝ (fun y => F i t y w) x (EuclideanSpace.single e 1) =
      F (next e i) t x w)
    {times : Set ℝ≥0} (htimes : Dense times) {w : Ω}
    (hagree : ∀ (i : ι) (t : times) x, W i t x w = F i t x w)
    (i : ι) (x v : Space d) (t : ℝ≥0) :
    W i t (x + v) w - W i t x w =
      ∫ r in (0 : ℝ)..1, spatialCoordinateDerivative (fun e => W (next e i) t (x + r • v) w) v := by
  let L (s : ℝ≥0) (y : Space d) := spatialCoordinateDerivative (fun e => W (next e i) s y w)
  have hc : Continuous fun p : ℝ≥0 × Space d => L p.1 p.2 :=
    continuous_spatialCoordinateDerivative.comp (continuous_pi fun e => hWc (next e i) w)
  have hleft : Continuous (fun s : ℝ≥0 => W i s (x + v) w - W i s x w) :=
    ((hWc i w).comp (continuous_id.prodMk continuous_const)).sub
      ((hWc i w).comp (continuous_id.prodMk continuous_const))
  have hright : Continuous (fun s : ℝ≥0 => ∫ r in (0 : ℝ)..1, L s (x + r • v) v) := by
    simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      setIntegral_congr_set Ioc_ae_eq_Icc]
    exact continuous_parametric_integral_of_continuous
      ((hc.comp (continuous_fst.prodMk (continuous_const.add
        (continuous_snd.smul continuous_const)))).clm_apply continuous_const) isCompact_Icc
  apply (Set.EqOn.closure (s := times) ?_ hleft hright) (htimes t)
  intro s hs
  have he (y : Space d) : fderiv ℝ (fun z => F i s z w) y = L s y :=
    eq_spatialCoordinateDerivative_of_apply_single fun e =>
      (hFd i s w y e).trans (hagree (next e i) ⟨s, hs⟩ y).symm
  have hd (r : ℝ) : HasDerivAt (fun a : ℝ => F i s (x + a • v) w) (L s (x + r • v) v) r := by
    have hline : HasDerivAt (fun a : ℝ => x + a • v) v r := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id r).smul_const v).const_add x
    rw [← he]
    exact (((hFs i s w).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt r hline
  have hi : Continuous (fun r : ℝ => L s (x + r • v) v) :=
    (hc.comp (continuous_const.prodMk (continuous_const.add
      (continuous_id.smul continuous_const)))).clm_apply continuous_const
  have hv := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (hi.intervalIntegrable 0 1)).symm
  simpa only [hagree i ⟨s, hs⟩, zero_smul, one_smul, add_zero] using hv

private theorem smooth_of_compatible_continuous_jets
    {W : ι → Space d → ℝ} (hW : ∀ i, Continuous (W i))
    (hD : ∀ i x, HasFDerivAt (W i)
      (spatialCoordinateDerivative (fun e => W (next e i) x)) x) :
    ∀ i, ContDiff ℝ ∞ (W i) := by
  intro i
  apply contDiff_infty.mpr
  intro n
  induction n generalizing i with
  | zero => exact contDiff_zero.mpr (hW i)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hD i x).differentiableAt, fun h => ?_, ?_⟩
    · norm_cast at h
    · have he : fderiv ℝ (W i) = fun x => spatialCoordinateDerivative (fun e => W (next e i) x) :=
        funext fun x => (hD i x).fderiv
      rw [he]
      unfold spatialCoordinateDerivative
      exact ContDiff.sum fun e _ =>
        (ContinuousLinearMap.smulRightL ℝ (Space d) ℝ
          (PiLp.proj 2 (fun _ : Fin d => ℝ) e)).contDiff.comp (ih (next e i))

/-- Jointly continuous modifications of a countable smooth spatial jet family
have smooth spatial slices after one common null-set patch. -/
theorem exists_smooth_timeSpace_jets [Countable ι]
    {W F : ι → ℝ≥0 → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hWm : ∀ i, Measurable (fun p : Ω × ℝ≥0 × EuclideanSpace ℝ (Fin d) => W i p.2.1 p.2.2 p.1))
    (hWc : ∀ i w, Continuous fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => W i p.1 p.2 w)
    (hWa : ∀ i t x, W i t x =ᵐ[P] F i t x)
    (hFs : ∀ i t w, ContDiff ℝ ∞ fun x => F i t x w)
    (hFd : ∀ i t w x e, fderiv ℝ (fun y => F i t y w) x (EuclideanSpace.single e 1) =
      F (next e i) t x w) :
    ∃ Z : ι → ℝ≥0 → EuclideanSpace ℝ (Fin d) → Ω → ℝ,
      (∀ i, Measurable (fun p : Ω × ℝ≥0 × EuclideanSpace ℝ (Fin d) => Z i p.2.1 p.2.2 p.1)) ∧
      (∀ i w, Continuous fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => Z i p.1 p.2 w) ∧
      (∀ i t x, Z i t x =ᵐ[P] F i t x) ∧
      ∀ i t w, ContDiff ℝ ∞ fun x => Z i t x w := by
  classical
  obtain ⟨times, htc, htd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  obtain ⟨points, hpc, hpd⟩ := TopologicalSpace.exists_countable_dense (Space d)
  let : Countable times := htc.to_subtype
  let : Countable points := hpc.to_subtype
  let bad := toMeasurable P {w | ¬ ∀ (i : ι) (t : times) (x : points), W i t x w = F i t x w}
  have hbad : MeasurableSet bad := measurableSet_toMeasurable _ _
  have hgood : ∀ᵐ w ∂P, w ∉ bad := by
    have he := ae_all_iff.2 fun i => ae_all_iff.2 fun t : times => ae_all_iff.2 fun x : points =>
      hWa i t x
    rw [ae_iff]
    simpa only [bad, not_not, Set.ofPred_mem_eq, measure_toMeasurable] using ae_iff.mp he
  let Z (i : ι) (t : ℝ≥0) (x : Space d) (w : Ω) := if w ∈ bad then 0 else W i t x w
  refine ⟨Z, fun i => Measurable.ite (hbad.preimage measurable_fst) measurable_const (hWm i),
    ?_, fun i t x => ?_, fun i t w => ?_⟩
  · intro i w
    by_cases h : w ∈ bad
    · simpa only [Z, ite_eq_left h] using (continuous_const (y := (0 : ℝ)) :
        Continuous fun _ : ℝ≥0 × Space d => (0 : ℝ))
    · simpa only [Z, ite_eq_right h] using hWc i w
  · filter_upwards [hgood, hWa i t x] with w h he
    simpa only [Z, ite_eq_right h] using he
  · by_cases h : w ∈ bad
    · simpa only [Z, ite_eq_left h] using (contDiff_const (c := (0 : ℝ)) :
        ContDiff ℝ ∞ fun _ : Space d => (0 : ℝ))
    · have hpt : ∀ (i : ι) (t : times) (x : points), W i t x w = F i t x w :=
        not_not.mp fun hn => h (subset_toMeasurable _ _ hn)
      have hc (i : ι) (s : ℝ≥0) : Continuous fun x => W i s x w :=
        (hWc i w).comp (continuous_const.prodMk continuous_id)
      have hagree (j : ι) (s : times) (x : Space d) : W j s x w = F j s x w :=
        (Set.EqOn.closure (fun y hy => hpt j s ⟨y, hy⟩)
          (hc j s) (hFs j s w).continuous) (hpd x)
      simp only [Z, ite_eq_right h]
      exact smooth_of_compatible_continuous_jets (next := next) (fun j => hc j t)
        (fun j x => Fields.Smooth.hasFDerivAt_of_segment_integral
          (continuous_spatialCoordinateDerivative.comp (continuous_pi fun e => hc (next e j) t))
          (fun y v => segment_identity_at_all_times hWc hFs hFd htd hagree j y v t) x) i

end MatrixChaos.Smooth
