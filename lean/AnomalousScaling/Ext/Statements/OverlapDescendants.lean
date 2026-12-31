module

public import AnomalousScaling.Ext.Statements.NegativeBesov
public import Homogenization.Geometry.OverlapCenters
public import Homogenization.Geometry.TriadicCubeTranslation
import AnomalousScaling.Ext.Statements.WeightExpansion
import Homogenization.Besov.Negative
import Homogenization.Geometry.CubeColoring
import Homogenization.Sobolev.Fractional.OverlapCount

/-!
# Overlapping cubes as translates of centred cubes

An overlapping cube `z + □_n ⊆ □_m`, `z ∈ 3^{n-1} ℤ^d`, is the translate by `z` of the triadic cube
`□_n`, and the translation maps the triadic subcubes of `□_n` of the scales `≤ n - 1` to triadic
subcubes of `□_m`. The mean over the overlapping cubes of a mean over such subcubes is at most
`3^d` times the mean over the subcubes of `□_m`.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

/-- The centred cube of which the overlapping cube of `S` is the translate by
`triadicCubeShift S`. -/
@[expose] def overlapOrigin (S : TriadicCube d) : TriadicCube d := originCube d (S.scale + 1)

/-- The translate, by the centre of the overlapping cube of `S`, of a triadic cube which is `k`
scales below `S`. -/
@[expose] def overlapCell (S : TriadicCube d) (k : ℕ) (T : TriadicCube d) : TriadicCube d :=
  translateCube (fun i ↦ 3 ^ k * S.index i) T

theorem cubeScaleFactor_overlapOrigin (S : TriadicCube d) :
    cubeScaleFactor (overlapOrigin S) = 3 * cubeScaleFactor S := by
  rw [overlapOrigin, cubeScaleFactor_originCube, cubeScaleFactor, zpow_add_one₀ (by norm_num)]
  ring

theorem overlap_cubeSet_eq_translateSet (S : TriadicCube d) :
    ScalarOverlap.cubeSet S = translateSet (triadicCubeShift S) (cubeSet (overlapOrigin S)) := by
  ext x
  have h : (3 : ℝ) ^ (S.scale + 1) = 3 * cubeScaleFactor S := cubeScaleFactor_overlapOrigin S
  rw [mem_translateSet_iff_sub_mem, overlapOrigin, mem_cubeSet_originCube_iff, h]
  refine forall_congr' fun i ↦ ?_
  rw [Pi.sub_apply, triadicCubeShift]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem overlap_openCubeSet_eq_translateSet (S : TriadicCube d) :
    ScalarOverlap.openCubeSet S =
      translateSet (triadicCubeShift S) (openCubeSet (overlapOrigin S)) := by
  ext x
  have h : (3 : ℝ) ^ (S.scale + 1) = 3 * cubeScaleFactor S := cubeScaleFactor_overlapOrigin S
  rw [mem_translateSet_iff_sub_mem, overlapOrigin, mem_openCubeSet_originCube_iff, h]
  refine forall_congr' fun i ↦ ?_
  rw [Pi.sub_apply, triadicCubeShift]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private theorem cubeScaleFactor_of_mem_overlapOrigin {S T : TriadicCube d} {k : ℕ}
    (hT : T ∈ descendantsAtDepth (overlapOrigin S) (k + 1)) :
    3 ^ k * cubeScaleFactor T = cubeScaleFactor S := by
  rw [cubeScaleFactor_eq_div_pow_of_mem_descendantsAtDepth hT, cubeScaleFactor_overlapOrigin,
    pow_succ]
  field_simp

/-- The cell of `T` is the translate of `T`. -/
theorem overlapCell_cubeSet_eq {S T : TriadicCube d} {k : ℕ}
    (hT : T ∈ descendantsAtDepth (overlapOrigin S) (k + 1)) :
    cubeSet (overlapCell S k T) = translateSet (triadicCubeShift S) (cubeSet T) := by
  ext x
  rw [overlapCell, mem_cubeSet_translateCube_iff, mem_translateSet_iff_sub_mem]
  have : (fun i ↦ (((3 ^ k * S.index i : ℤ) : ℝ)) * cubeScaleFactor T) = triadicCubeShift S := by
    funext i
    rw [triadicCubeShift, ← cubeScaleFactor_of_mem_overlapOrigin hT]
    push_cast
    ring
  rw [this]

private theorem overlapCell_cubeSet_subset {S T : TriadicCube d} {k : ℕ}
    (hT : T ∈ descendantsAtDepth (overlapOrigin S) (k + 1)) :
    cubeSet (overlapCell S k T) ⊆ ScalarOverlap.cubeSet S := by
  intro x hx
  rw [overlapCell_cubeSet_eq hT, mem_translateSet_iff_sub_mem] at hx
  rw [overlap_cubeSet_eq_translateSet, mem_translateSet_iff_sub_mem]
  exact cubeSet_subset_of_mem_descendantsAtDepth hT hx

/-- The cells of an overlapping cube of `Q` are triadic subcubes of `Q`. -/
theorem overlapCell_mem_descendantsAtDepth {Q S T : TriadicCube d} {j k : ℕ}
    (hS : S ∈ ScalarOverlap.centersAtDepth Q j)
    (hT : T ∈ descendantsAtDepth (overlapOrigin S) (k + 1)) :
    overlapCell S k T ∈ descendantsAtDepth Q (j + 1 + k) := by
  set x := cubeCenter (overlapCell S k T)
  have hx : x ∈ cubeSet (overlapCell S k T) := cubeCenter_mem _
  have hxQ : x ∈ cubeSet Q := ScalarOverlap.cubeSet_subset_cubeSet_of_mem_centersAtDepth hS
    (overlapCell_cubeSet_subset hT hx)
  obtain ⟨R, ⟨hR, hxR⟩, -⟩ := existsUnique_descendantAtDepth_mem_cubeSet (j + 1 + k) hxQ
  have hSs := scale_eq_sub_of_mem_descendantsAtDepth
    (ScalarOverlap.mem_descendantsAtDepth_of_mem_centersAtDepth hS)
  have hTs := scale_eq_sub_of_mem_descendantsAtDepth hT
  have hRs := scale_eq_sub_of_mem_descendantsAtDepth hR
  have hO : (overlapOrigin S).scale = S.scale + 1 := rfl
  have hscale : (overlapCell S k T).scale = R.scale := by
    change T.scale = R.scale
    push_cast at *
    omega
  by_contra hne
  have hne' : overlapCell S k T ≠ R := fun h ↦ hne (h ▸ hR)
  exact Set.disjoint_left.1 (disjoint_cubeSet_of_scale_eq_of_ne hscale hne') hx hxR

/-- The double count of the cells. -/
theorem sum_overlapCell_le (Q : TriadicCube d) (j k : ℕ) {a : TriadicCube d → ℝ}
    (ha : ∀ T, 0 ≤ a T) :
    ∑ S ∈ ScalarOverlap.centersAtDepth Q j, ∑ T ∈ descendantsAtDepth (overlapOrigin S) (k + 1),
        a (overlapCell S k T) ≤ 3 ^ d * ∑ T ∈ descendantsAtDepth Q (j + 1 + k), a T := by
  classical
  set D := descendantsAtDepth Q (j + 1 + k)
  have hinj : ∀ S : TriadicCube d, Function.Injective (overlapCell S k) := by
    intro S T T' h
    obtain ⟨n, z⟩ := T
    obtain ⟨n', z'⟩ := T'
    simp only [overlapCell, translateCube, TriadicCube.mk.injEq] at h ⊢
    exact ⟨h.1, funext fun i ↦ add_right_cancel (congrFun h.2 i)⟩
  have h1 : ∀ S ∈ ScalarOverlap.centersAtDepth Q j,
      ∑ T ∈ descendantsAtDepth (overlapOrigin S) (k + 1), a (overlapCell S k T) ≤
        ∑ T ∈ D, if cubeCenter T ∈ ScalarOverlap.cubeSet S then a T else 0 := by
    intro S hS
    rw [← Finset.sum_filter, ← Finset.sum_image (f := a) (g := overlapCell S k)
      (fun T _ T' _ h ↦ hinj S h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun T _ _ ↦ ha T
    intro T hT
    obtain ⟨T', hT', rfl⟩ := Finset.mem_image.1 hT
    exact Finset.mem_filter.2 ⟨overlapCell_mem_descendantsAtDepth hS hT',
      overlapCell_cubeSet_subset hT' (cubeCenter_mem _)⟩
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (ha T)
  exact_mod_cast Gagliardo.card_centersAtDepth_filter_mem_le Q j (cubeCenter T)

/-- The mean over the overlapping cubes of depth `j` of the means over the cells is at most `3^d`
times the mean over the triadic subcubes. -/
theorem centersAverage_descendantsAverage_overlapCell_le (Q : TriadicCube d) (j k : ℕ)
    {a : TriadicCube d → ℝ} (ha : ∀ T, 0 ≤ a T) :
    ScalarOverlap.centersAverage Q j (fun S ↦ descendantsAverage (overlapOrigin S) (k + 1) fun T ↦
        a (overlapCell S k T)) ≤ 3 ^ d * descendantsAverage Q (j + 1 + k) a := by
  have hcard : ((3 ^ j) ^ d : ℝ) ≤ (ScalarOverlap.centersAtDepth Q j).card := by
    have h := ScalarOverlap.descendantsAtDepth_card_le_centersAtDepth_card Q j
    rw [descendantsAtDepth_card] at h
    have h' : (((3 ^ d) ^ j : ℕ) : ℝ) ≤ (ScalarOverlap.centersAtDepth Q j).card := by
      exact_mod_cast h
    rw [← pow_mul, mul_comm, pow_mul] at h'
    push_cast at h'
    exact h'
  have hsum : 0 ≤ ∑ T ∈ descendantsAtDepth Q (j + 1 + k), a T := Finset.sum_nonneg fun T _ ↦ ha T
  unfold ScalarOverlap.centersAverage descendantsAverage
  simp only [descendantsAtDepth_card]
  rw [← Finset.mul_sum, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (sum_overlapCell_le Q j k ha) (by positivity)).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hsum
  rw [mul_comm _ ((3 : ℝ) ^ d)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  push_cast
  calc ((3 : ℝ) ^ d) ^ (j + 1 + k) = (3 ^ j) ^ d * (3 ^ d) ^ (k + 1) := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring
    _ ≤ _ := by gcongr

/-- The mean over a cell is the mean over the original cube of the translated field. -/
theorem cubeAverageVec_overlapCell {S T : TriadicCube d} {k : ℕ}
    (hT : T ∈ descendantsAtDepth (overlapOrigin S) (k + 1)) (F : Vec d → Vec d) :
    cubeAverageVec (overlapCell S k T) F =
      cubeAverageVec T fun x ↦ F (x + triadicCubeShift S) := by
  funext i
  have hvol : cubeVolume (overlapCell S k T) = cubeVolume T := by
    rw [cubeVolume_eq_scaleFactor_pow, cubeVolume_eq_scaleFactor_pow, overlapCell,
      cubeScaleFactor_translateCube]
  rw [cubeAverageVec, cubeAverageVec, cubeAverage, cubeAverage, hvol, overlapCell_cubeSet_eq hT,
    ← setIntegral_comp_addRight_translateSet]

end AnomalousScaling
