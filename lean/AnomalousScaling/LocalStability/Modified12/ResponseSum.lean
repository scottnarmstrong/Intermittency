module

public import AnomalousScaling.LocalStability.Modified12.Subdivision
public import AnomalousScaling.Prelim.Defs.Response
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Prelim.Compare.OffGrid
import Algsuperdiff.Section3.Provider.Homogenization.ObservationScaleFiniteCoverDepth
import Homogenization.Book.Ch02.Theorems.HomogenizationError.ResponseBounds

/-!
# Subadditivity on the stopped subcubes

ABK26 (2.15) and the volume fractions of the surviving cubes give the response inequality
of AZ §12, line 333. The remainder vanishes by a uniform bound for descendant responses.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter
open Algsuperdiff.Section3.Provider.Homogenization.ObservationScaleFiniteCoverInternal
  (normalizedBlockResponseMax_le_descendantsAverage)
open scoped Classical ENNReal Pointwise Topology

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

private theorem modified_descendants_scale (P : TriadicCube d) (n : ℕ) :
    descendantsAtScale P (P.scale - n) = descendantsAtDepth P n := by
  rw [descendantsAtScale_eq_descendantsAtDepth P (by omega), sub_sub_cancel,
    Int.toNat_natCast]

private theorem modified_response_translate [NeZero d] {x : Vec d} {j : ℤ} {b : CoeffField d}
    {F : TriadicCoeffFamily d} (hF : IsFamilyOn F j (rigidPull (1 : Mat d) x b))
    {σ : ℝ} (hσ : 0 < σ) {P : TriadicCube d} {n : ℕ} (hP : P ∈ descendantsAtDepth (originCube d j) n) :
    coarseJ (translateSet x (openCubeSet P)) b σ =
      normalizedBlockResponseMax P F (σ • (1 : Mat d)) := by
  have he : matVecMul (1 : Mat d) '' (x +ᵥ openCubeSet P) =
      translateSet x (openCubeSet P) := by
    ext y
    rw [Set.mem_image, mem_translateSet_iff_sub_mem]
    simp only [show ∀ z : Vec d, matVecMul (1 : Mat d) z = z from Matrix.one_mulVec,
      exists_eq_right, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
  rw [← he, coarseJ_image_rigid (one_mem _), normalizedBlockResponseMax_eq_coarseJ F P hσ]
  have hP' : P ∈ descendantsAtScale (originCube d j) (j - n) := by
    change P ∈ descendantsAtScale (originCube d j) ((originCube d j).scale - n)
    rwa [modified_descendants_scale]
  exact (coarseJ_congr_ae (hF.coeffOn_aeeq (by omega) hP') σ).symm

private theorem modified_response_partial_sum (W : Set (Vec d)) (L : ℤ) (x : Vec d)
    (P : TriadicCube d) (f : TriadicCube d → ℝ)
    (hf : ∀ Q, f Q ≤ ((3 : ℝ) ^ d)⁻¹ * ∑ R ∈ childCubes Q, f R)
    (n : ℕ) :
    let F := modifiedPatchCandidates W L x P
    let w := ((3 : ℝ) ^ d)⁻¹
    f P ≤ (∑ m ∈ Finset.range n, w ^ m *
      ∑ Q ∈ (F m).filter (modifiedPatchStops W L x), f Q) +
      w ^ n * ∑ Q ∈ F n, f Q := by
  intro F w
  induction n with
  | zero => simp [F, modifiedPatchCandidates]
  | succ n ih =>
    refine ih.trans ?_
    have hsplit : ∑ Q ∈ F n, f Q =
        (∑ Q ∈ (F n).filter (modifiedPatchStops W L x), f Q) +
        ∑ Q ∈ (F n).filter (fun Q ↦ ¬ modifiedPatchStops W L x Q), f Q :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [Finset.sum_range_succ, hsplit, mul_add, add_assoc]
    refine add_le_add le_rfl (add_le_add le_rfl ?_)
    rw [pow_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.sum_le_sum fun Q _ ↦ hf Q).trans_eq ?_
    rw [← Finset.mul_sum, show F (n + 1) =
      ((F n).filter fun Q ↦ ¬ modifiedPatchStops W L x Q).biUnion childCubes from rfl,
      Finset.sum_biUnion]
    exact fun Q _ R _ h ↦ disjoint_childCubes_of_ne h

private theorem modified_live_response_tendsto [NeZero d] (z x : Vec d) (L : ℤ)
    (P : TriadicCube d) (f : TriadicCube d → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf0 : ∀ Q, 0 ≤ f Q)
    (hf : ∀ n : ℕ, ∀ Q ∈ descendantsAtDepth P n, f Q ≤ B) :
    Tendsto (fun n : ℕ ↦ (((3 : ℝ) ^ d)⁻¹) ^ n *
      ∑ Q ∈ (modifiedPatchCandidates (cube z L) L x P n).filter
        (fun Q ↦ ¬ modifiedPatchStops (cube z L) L x Q), f Q) atTop (𝓝 0) := by
  obtain ⟨C, hC, hfrac⟩ := modified_patch_subdivision_fraction d
  let W := cube z L
  let F := modifiedPatchCandidates W L x P
  let live := fun n ↦ (F n).filter fun Q ↦ ¬ modifiedPatchStops W L x Q
  let w := ((3 : ℝ) ^ d)⁻¹
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (3⁻¹ : ℝ)) (by norm_num : (3⁻¹ : ℝ) < 1)).mul_const (C * B)
  rw [zero_mul] at hlim
  refine squeeze_zero (fun n ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun Q _ ↦ hf0 Q))
    (fun n ↦ ?_) hlim
  have hle : ∑ Q ∈ live n, f Q ≤ ((live n).card : ℝ) * B := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun Q hQ ↦ hf n Q (modifiedPatchCandidates_subset W L x P n
      (Finset.mem_of_mem_filter Q hQ))
  calc
    _ ≤ w ^ n * (((live n).card : ℝ) * B) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (w ^ n * ((live n).card : ℝ)) * B := by ring
    _ ≤ (C * (3⁻¹ : ℝ) ^ n) * B := mul_le_mul_of_nonneg_right (hfrac z x L P n).1 hB
    _ = _ := by ring

/-- The response on the starting cube is at most the sum of the responses on
the stopped cubes with weights equal to their volume fractions. -/
theorem modified_coarseJ_le_stopped_sum [NeZero d] (z x : Vec d) (L j : ℤ)
    {b : CoeffField d} (hb : IsUniformlyElliptic (cube x j) b) {σ : ℝ} (hσ : 0 < σ) :
    let W := cube z L
    ENNReal.ofReal (coarseJ (cube x j) b σ) ≤
      ∑' n : ℕ, ENNReal.ofReal ((((3 : ℝ) ^ d)⁻¹) ^ n) *
        ∑ Q ∈ (modifiedPatchCandidates W L x (originCube d j) n).filter
          (modifiedPatchStops W L x),
          ENNReal.ofReal (coarseJ (translateSet x (openCubeSet Q)) b σ) := by
  intro W
  let P := originCube d j
  let w := ((3 : ℝ) ^ d)⁻¹
  let stop := modifiedPatchStops W L x
  let cand := modifiedPatchCandidates W L x P
  let dead := fun n ↦ (cand n).filter stop
  let live := fun n ↦ (cand n).filter fun Q ↦ ¬ stop Q
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hb' : IsUniformlyElliptic (rotCube (1 : Mat d) x j) b := by rwa [compare_rotCube_one]
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR hb'
  let a₀ := σ • (1 : Mat d)
  let f := fun Q ↦ normalizedBlockResponseMax Q F a₀
  let B := max 0 (normalizedBlockResponseUniformBound P F a₀)
  have hf0 (Q : TriadicCube d) : 0 ≤ f Q := by
    change 0 ≤ normalizedBlockResponseMax Q F (σ • (1 : Mat d))
    rw [normalizedBlockResponseMax_eq_coarseJ F Q hσ]
    exact coarseJ_nonneg ..
  have hB (n : ℕ) (Q : TriadicCube d) (hQ : Q ∈ descendantsAtDepth P n) : f Q ≤ B := by
    rw [← modified_descendants_scale] at hQ
    exact (normalizedBlockResponseMax_le_uniform_of_mem_descendantsAtScale F a₀ hQ).trans
      (le_max_right _ _)
  have hrem := modified_live_response_tendsto z x L P f (le_max_left _ _) hf0 hB
  have hsub (Q : TriadicCube d) : f Q ≤ w * ∑ R ∈ childCubes Q, f R := by
    simpa only [descendantsAverage, descendantsAtDepth_one, childCubes_card, Nat.cast_pow,
      Nat.cast_ofNat] using normalizedBlockResponseMax_le_descendantsAverage Q 1 F a₀
  have ht (n : ℕ) (Q : TriadicCube d) (hQ : Q ∈ cand n) :
      coarseJ (translateSet x (openCubeSet Q)) b σ = f Q :=
    modified_response_translate hF hσ (modifiedPatchCandidates_subset W L x P n hQ)
  have hroot : coarseJ (cube x j) b σ = f P := by
    have hc : cube x j = translateSet x (openCubeSet P) := by
      ext y
      rw [mem_translateSet_iff_sub_mem, cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
        neg_add_eq_sub]
    rw [hc]
    exact ht 0 P (Finset.mem_singleton_self P)
  rw [hroot]
  let S : ℝ≥0∞ := ∑' n, ENNReal.ofReal (w ^ n) *
    ∑ Q ∈ dead n, ENNReal.ofReal (coarseJ (translateSet x (openCubeSet Q)) b σ)
  change ENNReal.ofReal (f P) ≤ S
  have hlim := (ENNReal.tendsto_ofReal hrem).const_add S
  rw [ENNReal.ofReal_zero, add_zero] at hlim
  refine ge_of_tendsto' hlim fun n ↦ ?_
  have hpart : f P ≤ (∑ m ∈ Finset.range (n + 1), w ^ m * ∑ Q ∈ dead m, f Q) +
        w ^ n * ∑ Q ∈ live n, f Q := by
    rw [Finset.sum_range_succ, add_assoc, ← mul_add, show dead n = (cand n).filter stop from rfl,
      show live n = (cand n).filter (fun Q ↦ ¬ stop Q) from rfl,
      Finset.sum_filter_add_sum_filter_not]
    exact modified_response_partial_sum W L x P f hsub n
  refine (ENNReal.ofReal_le_ofReal hpart).trans (ENNReal.ofReal_add_le.trans
    (add_le_add ?_ le_rfl))
  rw [ENNReal.ofReal_sum_of_nonneg (fun m _ ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun Q _ ↦ hf0 Q))]
  refine (Finset.sum_le_sum fun m _ ↦ ?_).trans (ENNReal.sum_le_tsum _)
  rw [ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun Q _ ↦ hf0 Q)]
  apply le_of_eq
  apply congrArg (fun y ↦ ENNReal.ofReal (w ^ m) * y)
  exact Finset.sum_congr rfl fun Q hQ ↦ congrArg ENNReal.ofReal
    (ht m Q ((Finset.mem_filter.mp (show Q ∈ (cand m).filter stop from hQ)).1)).symm

end AnomalousScaling.LocalStability
