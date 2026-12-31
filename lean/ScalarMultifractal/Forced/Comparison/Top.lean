module

public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Prelim.Defs.Paths
public import ScalarMultifractal.Forced.Comparison.Stream
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.Defs.ShellBand
import AnomalousScaling.Weighted.TransferB.Fields
import IntermittentField.Exponents.Projections.ShellBudget
import IntermittentField.Frozen.pathError_eq_cubeError
import ScalarMultifractal.Forced.Comparison.Shells

/-! # A stream with all shells as a cutoff field (Section 13)

Source: `sections/14-forced.tex:19-32`. Let `k - k_p` be a `C²` field of antisymmetric matrices.
After a change of the shells above the scale `p` only, every cutoff `k_r`, `r > p`, is `k + C_r`
with a constant antisymmetric matrix `C_r`. For `C_r = -(k - k_r)_{x + □_r}` the errors
`e(x + □_r; m)` of the new environment, for every top `m`, are the errors of the stream `k`. So the
statements for cutoff fields pass to the field with all shells, with no limit `m → ∞`. -/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.TwoLevel IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix.Norms.Elementwise

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- The average over a cube of a continuous matrix field plus a constant. -/
private theorem volumeAverageMat_add_const (x : Vec d) (r : ℤ) {f : Vec d → Mat d}
    (hf : Continuous f) (c : Mat d) :
    volumeAverageMat (cube x r) (fun y ↦ f y + c) = volumeAverageMat (cube x r) f + c := by
  have hQ := cube_isDomain x r
  have : IsFiniteMeasure (volume.restrict (cube x r)) :=
    isFiniteMeasure_restrict.2 hQ.2.1.measure_lt_top.ne
  have hv : (volume (cube x r)).toReal ≠ 0 :=
    (ENNReal.toReal_pos (hQ.1.measure_pos volume hQ.2.2).ne' hQ.2.1.measure_lt_top.ne).ne'
  ext i j
  change _ * ∫ y in cube x r, (f y i j + c i j) = _ * (∫ y in cube x r, f y i j) + c i j
  have hi : IntegrableOn (fun y ↦ f y i j) (cube x r) :=
    ((hf.matrix_elem i j).continuousOn.integrableOn_compact hQ.2.1.isCompact_closure).mono_set
      subset_closure
  rw [integral_add hi (integrable_const _), integral_const, mul_add, smul_eq_mul,
    measureReal_restrict_apply_univ,
    Measure.real, inv_mul_cancel_left₀ hv]

/-- The size `skewSize` in `Z^∞_I` is finite: on a cube, the first two derivatives of `k - k_p` are
bounded. -/
theorem skewSize_stream_ne_top {ω : ℤ → ShellField d} (hω : Cutoff.LowerTailGood ω)
    {k : Vec d → Mat d} {p : ℤ}
    (hk : ContDiff ℝ 2 fun y ↦ k y - cutoffSum p ω y)
    (hskew : ∀ y, matTranspose (k y - cutoffSum p ω y) = -(k y - cutoffSum p ω y)) {σ : ℝ}
    (hσ : 0 < σ) (x : Vec d) :
    skewSize σ p (cube x p) (fun y ↦ k y - cutoffSum p ω y) ≠ ⊤ := by
  obtain ⟨ω', h'⟩ := exists_prescribed_cutoffs hω p (fun r y ↦ if r ≤ p then 0 else k y -
    cutoffSum p ω y)
    (fun r ↦ by
      by_cases h : r ≤ p <;> simp only [h, ite_true, ite_false]; exacts [contDiff_const, hk])
    (fun r y i j ↦ by
      by_cases h : r ≤ p
      · simp [h]
      · simp only [h, ite_false]
        exact congrFun (congrFun (hskew y) j) i)
    fun y ↦ by simp
  have hband : (fun y ↦ k y - cutoffSum p ω y) = shellBand ω' p (p + 1) := funext fun y ↦ by
    have h₁ := h' 0 (p + 1) (by lia) y
    rw [coeffField_eq_add_shellBand 0 ω' p, h' 0 p le_rfl y, ite_eq_left le_rfl, add_zero,
      ite_eq_right (by lia)] at h₁
    exact (add_left_cancel h₁).symm
  have hD := cube_isDomain x p
  rw [hband]
  exact ((exproj_skewSize_shellBand_le hσ (by lia) hD.1.measurableSet hD.2.1
    (compare_cube_domain x p).1.convex ω').trans_lt ENNReal.ofReal_lt_top).ne

/-- The shells above `p` can be changed so that the cutoffs above `p` are `k + C_r`, and the errors
on the cubes `x + □_r`, `r ≥ p`, with every top above `p` are those of the stream `k`. -/
theorem exists_cutoffs_of_stream (M : ABKModel d) {ω : ℤ → ShellField d}
    (hω : Cutoff.LowerTailGood ω)
    {k : Vec d → Mat d} (p : ℤ) (hk : ContDiff ℝ 2 fun y ↦ k y - cutoffSum p ω y)
    (hskew : ∀ y, matTranspose (k y - cutoffSum p ω y) = -(k y - cutoffSum p ω y)) (x : Vec d) :
    ∃ (ω' : ℤ → ShellField d) (C : ℤ → Mat d), (∀ r, matTranspose (C r) = -C r) ∧
      (∀ y, coeffField M.nu p ω' y = coeffField M.nu p ω y) ∧
      (∀ r, p < r → ∀ y, coeffField M.nu r ω' y = M.nu • (1 : Mat d) + k y + C r) ∧
      ∀ r m, p ≤ r → r ≤ m → p < m → haveI := neZero_of_model M
        pathError M.nu (sigmaBar M) ∅ 1 ω' x r m = streamError M k x r ω := by
  have := neZero_of_model M
  have hband (r : ℤ) (y : Vec d) : k y - cutoffSum r ω y = k y - cutoffSum p ω y -
    shellBand ω p r y := by
    simp only [shellBand]
    abel
  have hcont (r : ℤ) : Continuous fun y ↦ k y - cutoffSum r ω y := by
    simp only [hband r]
    exact hk.continuous.sub (continuous_matrix fun i j ↦ (contDiff_shellBand ω p r i j).continuous)
  let C (r : ℤ) : Mat d := -volumeAverageMat (cube x r) fun y ↦ k y - cutoffSum r ω y
  have hC (r : ℤ) : matTranspose (C r) = -C r := by
    have h := Weighted.matTranspose_volumeAverageMat_of_skew (cube_isDomain x r).1.measurableSet
      (K := fun y ↦ k y - cutoffSum r ω y) fun y _ ↦ by
        rw [hband, matTranspose, Matrix.transpose_sub, ← matTranspose, ← matTranspose, hskew,
          matTranspose_shellBand, neg_sub, sub_neg_eq_add]
        abel
    change (-_ : Mat d).transpose = _
    rw [Matrix.transpose_neg]
    exact congrArg Neg.neg h
  have hsk {B : Mat d} (h : matTranspose B = -B) (i j : Fin d) : B i j = -B j i := by
    have := congrFun (congrFun h j) i
    exact this
  obtain ⟨ω', h'⟩ := exists_prescribed_cutoffs hω p
    (fun r y ↦ if r ≤ p then 0 else k y - cutoffSum p ω y + C r)
    (fun r ↦ by
      by_cases h : r ≤ p <;> simp only [h, ite_true, ite_false]
      exacts [contDiff_const, hk.add contDiff_const])
    (fun r y i j ↦ by
      by_cases h : r ≤ p
      · simp [h]
      · simp only [h, ite_false, Matrix.add_apply]
        rw [hsk (hskew y) i j, hsk (hC r) i j, neg_add])
    fun y ↦ by simp
  have hcoef (y : Vec d) : coeffField M.nu p ω y = M.nu • (1 : Mat d) + cutoffSum p ω y := by
    simp only [coeffField, cutoffSum, dite_eq_left hω, Cutoff.coefficientCutoff_apply]
  have hp (y : Vec d) : coeffField M.nu p ω' y = coeffField M.nu p ω y := by
    simp [h' M.nu p le_rfl y]
  have hr (r : ℤ) (h : p < r) (y : Vec d) : coeffField M.nu r ω' y = M.nu • (1 : Mat d) +
    k y + C r := by
    rw [h' M.nu r h.le y, ite_eq_right h.not_ge, hcoef]
    abel
  refine ⟨ω', C, hC, hp, hr, fun r m hpr hrm hpm ↦ ?_⟩
  rw [pathError_eq_cubeError M ∅ ω' x hrm, pathCentre_empty, cubeError, streamError]
  have hshift : Root.rootCutoffShift M.nu 1 x r m ω' =
      volumeAverageMat (cube x r) (fun y ↦ k y - cutoffSum r ω y) + C m := by
    rw [Root.rootCutoffShift, ite_eq_left hrm, compare_rotCube_one]
    rcases hpr.eq_or_lt with rfl | hpr
    · rw [← volumeAverageMat_add_const x p (hcont p)]
      refine congrArg _ (funext fun y ↦ ?_)
      rw [hr m hpm, hp, hcoef]
      abel
    · have h := volumeAverageMat_add_const x r (f := fun _ ↦ 0) continuous_const (C m - C r)
      have h0 : volumeAverageMat (cube x r) (fun _ ↦ (0 : Mat d)) = 0 := by
        ext i j
        simp [volumeAverageMat, volumeAverage]
      rw [h0] at h
      simp only [zero_add] at h
      have hf : (fun y ↦ coeffField M.nu m ω' y - coeffField M.nu r ω' y) = fun _ ↦ C m - C r :=
        funext fun y ↦ by rw [hr m hpm, hr r hpr, add_sub_add_left_eq_sub]
      rw [hf, h, sub_eq_neg_add, neg_neg]
  refine congrArg (homogErrorS (1 / 32) 1 x r · (sigmaBar M r)) (funext fun y ↦ ?_)
  rw [hshift, hr m hpm]
  abel

end ScalarMultifractal.Forced
