module

public import AnomalousScaling.LocalStability.Whitney.Patch
public import AnomalousScaling.Frozen.Defs.cube
public import Homogenization.Geometry.TriadicPartition
import AnomalousScaling.LocalStability.Modified12.Layer
import Homogenization.Geometry.BoundaryLayer
import Homogenization.Geometry.CubeMeasure
import Homogenization.Geometry.Translation
import Mathlib.MeasureTheory.Measure.Real

/-!
# Triadic subdivision at the graded patch

The exterior test and the radius test are those of AZ §12, lines 329–333. The
cubes are in the frame translated by the centre of the starting cube.
-/

public section

open Homogenization MeasureTheory Metric Set
open AnomalousScaling.LocalStability.Whitney
open scoped Classical

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

/-- The two stopping alternatives of AZ 12:331 on the translated open cube. -/
@[expose] def modifiedPatchStops (W : Set (Vec d)) (L : ℤ) (x : Vec d) (Q : TriadicCube d) : Prop :=
  Disjoint (translateSet x (openCubeSet Q)) (patch W L) ∨
    ∀ y ∈ translateSet x (openCubeSet Q), (3 : ℝ) ^ (Q.scale + 1) ≤ patchRadius W L y

/-- At each depth keep only the cubes whose strict ancestors fail both stopping tests. -/
@[expose] noncomputable def modifiedPatchCandidates (W : Set (Vec d)) (L : ℤ) (x : Vec d)
    (P : TriadicCube d) : ℕ → Finset (TriadicCube d) :=
  fun
    | 0 => {P}
    | n + 1 => ((modifiedPatchCandidates W L x P n).filter
        fun Q ↦ ¬ modifiedPatchStops W L x Q).biUnion childCubes

theorem modifiedPatchCandidates_subset (W : Set (Vec d)) (L : ℤ) (x : Vec d)
    (P : TriadicCube d) (n : ℕ) :
    modifiedPatchCandidates W L x P n ⊆ descendantsAtDepth P n := by
  classical
  induction n with
  | zero => exact subset_rfl
  | succ n ih =>
    exact Finset.biUnion_subset_biUnion_of_subset_left _ ((Finset.filter_subset _ _).trans ih)

private theorem modified_translatedCube_ball (x : Vec d) (Q : TriadicCube d) :
    translateSet x (openCubeSet Q) = ball (x + cubeCenter Q) ((3 : ℝ) ^ Q.scale / 2) := by
  rw [← ball_cubeCenter_eq_openCubeSet, ← preimage_subRight_eq_translateSet,
    cubeRadius, cubeScaleFactor]
  ext y
  simp only [mem_preimage, mem_ball, dist_eq_norm, sub_sub, add_comm x (cubeCenter Q)]
  rw [mul_comm (1 / 2 : ℝ), mul_one_div]

private theorem modified_cube_in_radius_layer [NeZero d] {W : Set (Vec d)} {L : ℤ}
    {x : Vec d} {Q : TriadicCube d} (hQ : ¬ modifiedPatchStops W L x Q) :
    translateSet x (openCubeSet Q) ⊆ {y | -(3 : ℝ) ^ Q.scale < patchRadius W L y ∧
      patchRadius W L y ≤ 4 * (3 : ℝ) ^ Q.scale} := by
  have hn := not_or.mp hQ
  obtain ⟨u, hu, hup⟩ := Set.not_disjoint_iff.1 hn.1
  push Not at hn
  obtain ⟨v, hv, hvr⟩ := hn.2
  have hpos : 0 < (3 : ℝ) ^ Q.scale := by positivity
  have hd {a b : Vec d} (ha : a ∈ translateSet x (openCubeSet Q))
      (hb : b ∈ translateSet x (openCubeSet Q)) : dist a b ≤ (3 : ℝ) ^ Q.scale := by
    rw [modified_translatedCube_ball] at ha hb
    have := dist_triangle_right a b (x + cubeCenter Q)
    linarith only [this, mem_ball.1 ha, mem_ball.1 hb]
  intro y hy
  have hu' := (abs_le.1 ((abs_patchRadius_sub_le W L y u).trans
    (div_le_div_of_nonneg_right (hd hy hu) (by norm_num)))).1
  have hv' := (abs_le.1 ((abs_patchRadius_sub_le W L y v).trans
    (div_le_div_of_nonneg_right (hd hy hv) (by norm_num)))).2
  change 0 < patchRadius W L u at hup
  rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)] at hvr
  exact ⟨by linarith only [hu', hup, hpos], by linarith only [hv', hvr, hpos]⟩

private theorem modified_layer_count_aux {x : Vec d} {P : TriadicCube d} {n : ℕ}
    (F : Finset (TriadicCube d)) (hF : F ⊆ descendantsAtDepth P n) {A : Set (Vec d)}
    (hA : volume A ≠ ⊤) (hFA : ∀ Q ∈ F, translateSet x (openCubeSet Q) ⊆ A) :
    (F.card : ℝ) * ((3 : ℝ) ^ (P.scale - n)) ^ d ≤ volume.real A := by
  have hpair : (↑F : Set (TriadicCube d)).PairwiseDisjoint
      (fun Q ↦ translateSet x (openCubeSet Q)) := by
    intro Q hQ R hR hne
    change Disjoint (translateSet x (openCubeSet Q)) (translateSet x (openCubeSet R))
    rw [← preimage_subRight_eq_translateSet, ← preimage_subRight_eq_translateSet]
    exact (pairwiseDisjoint_openCubeSet_descendantsAtDepth P n (hF hQ) (hF hR) hne).preimage _
  have hmeasure : volume.real (⋃ Q ∈ F, translateSet x (openCubeSet Q)) =
      ∑ Q ∈ F, volume.real (translateSet x (openCubeSet Q)) :=
    measureReal_biUnion_finset hpair (fun Q _ ↦ by
      rw [← preimage_subRight_eq_translateSet]
      exact (measurableSet_openCubeSet Q).preimage (continuous_id.sub continuous_const).measurable)
      (fun Q _ ↦ by rw [volume_translateSet_eq]; exact (volume_openCubeSet_lt_top Q).ne)
  have he (Q : TriadicCube d) (hQ : Q ∈ F) :
      volume.real (translateSet x (openCubeSet Q)) = ((3 : ℝ) ^ (P.scale - n)) ^ d := by
    rw [measureReal_def, volume_translateSet_eq, volume_openCubeSet_toReal, cubeVolume_eq_pow_scale,
      scale_eq_sub_of_mem_descendantsAtDepth (hF hQ)]
  rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul] at hmeasure
  rw [← hmeasure]
  exact measureReal_mono (iUnion₂_subset hFA) hA

private theorem modified_live_fraction [NeZero d] {C : ℝ}
    (hLayer : ∀ (z c : Vec d) (L : ℤ) (s h : ℝ), 0 < h → h ≤ s →
      volume.real ({y | -h < patchRadius (cube z L) L y ∧
        patchRadius (cube z L) L y ≤ 4 * h} ∩ ball c (s / 2)) ≤ C * h * s ^ (d - 1))
    (z x : Vec d) (L : ℤ) (P : TriadicCube d) (n : ℕ)
    (F : Finset (TriadicCube d)) (hF : F ⊆ descendantsAtDepth P n)
    (hlive : ∀ Q ∈ F, ¬ modifiedPatchStops (cube z L) L x Q) :
    (((3 : ℝ) ^ d)⁻¹) ^ n * (F.card : ℝ) ≤ C * (3⁻¹ : ℝ) ^ n := by
  let s : ℝ := (3 : ℝ) ^ P.scale
  let h : ℝ := (3 : ℝ) ^ (P.scale - n)
  let A := {y | -h < patchRadius (cube z L) L y ∧
      patchRadius (cube z L) L y ≤ 4 * h} ∩ ball (x + cubeCenter P) (s / 2)
  have hh : 0 < h := by positivity
  have hs : 0 < s := by positivity
  have hhs : h ≤ s := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hFA (Q : TriadicCube d) (hQ : Q ∈ F) :
      translateSet x (openCubeSet Q) ⊆ A := by
    have hscale := scale_eq_sub_of_mem_descendantsAtDepth (hF hQ)
    have hsub := modified_cube_in_radius_layer (hlive Q hQ)
    rw [hscale] at hsub
    refine subset_inter hsub ?_
    have hP : translateSet x (openCubeSet Q) ⊆ translateSet x (openCubeSet P) := by
      rw [← preimage_subRight_eq_translateSet, ← preimage_subRight_eq_translateSet]
      exact preimage_mono (openCubeSet_subset_of_mem_descendantsAtDepth (hF hQ))
    rwa [modified_translatedCube_ball x P] at hP
  have hvol := (modified_layer_count_aux F hF
    (measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne) hFA).trans
      (hLayer z (x + cubeCenter P) L s h hh hhs)
  have he : h = s * (3⁻¹ : ℝ) ^ n := by
    dsimp [h, s]
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast, inv_pow, div_eq_mul_inv]
  change (F.card : ℝ) * h ^ d ≤ _ at hvol
  rw [he, mul_pow, ← pow_mul, mul_comm n d, pow_mul, inv_pow] at hvol
  have hleft : (F.card : ℝ) * (s ^ d * (((3 : ℝ) ^ d)⁻¹) ^ n) =
      ((((3 : ℝ) ^ d)⁻¹) ^ n * (F.card : ℝ)) * s ^ d := by ring
  have hright : C * (s * (3⁻¹ : ℝ) ^ n) * s ^ (d - 1) =
      (C * (3⁻¹ : ℝ) ^ n) * s ^ d := by
    conv_rhs => rw [show d = (d - 1) + 1 by have := NeZero.pos d; omega, pow_succ]
    ring
  rw [hleft, hright] at hvol
  exact le_of_mul_le_mul_right hvol (by positivity)

/-- At each depth the live cubes occupy a fraction at most C · 3⁻ⁿ of the
starting cube. At every positive depth the same bound holds for the stopped cubes. -/
theorem modified_patch_subdivision_fraction (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z x : Vec d) (L : ℤ) (P : TriadicCube d) (n : ℕ),
      let W := cube z L
      let F := modifiedPatchCandidates W L x P n
      (((3 : ℝ) ^ d)⁻¹) ^ n * ((F.filter
        fun Q ↦ ¬ modifiedPatchStops W L x Q).card : ℝ) ≤ C * (3⁻¹ : ℝ) ^ n ∧
      (((3 : ℝ) ^ d)⁻¹) ^ n * ((F.filter
        fun Q ↦ modifiedPatchStops W L x Q).card : ℝ) ≤ max 1 (3 * C) * (3⁻¹ : ℝ) ^ n := by
  classical
  obtain ⟨C, hC, hLayer⟩ := modified_patch_layer_volume d
  refine ⟨C, hC, fun z x L P n ↦ ?_⟩
  let W := cube z L
  let F := modifiedPatchCandidates W L x P
  let live := fun m ↦ (F m).filter fun Q ↦ ¬ modifiedPatchStops W L x Q
  have hl (m : ℕ) : (((3 : ℝ) ^ d)⁻¹) ^ m * ((live m).card : ℝ) ≤ C * (3⁻¹ : ℝ) ^ m :=
    modified_live_fraction hLayer z x L P m _ ((Finset.filter_subset _ _).trans
      (modifiedPatchCandidates_subset W L x P m)) (fun Q hQ ↦ (Finset.mem_filter.1 hQ).2)
  refine ⟨hl n, ?_⟩
  cases n with
  | zero =>
    simp only [pow_zero, one_mul, mul_one]
    exact (by exact_mod_cast (Finset.card_filter_le ({P} : Finset (TriadicCube d)) _) :
      ((({P} : Finset (TriadicCube d)).filter _).card : ℝ) ≤ 1) |>.trans (le_max_left _ _)
  | succ m =>
    have hcard : ((F (m + 1)).filter (modifiedPatchStops W L x)).card ≤ (live m).card * 3 ^ d := by
      refine (Finset.card_filter_le _ _).trans ?_
      change ((live m).biUnion childCubes).card ≤ _
      simpa only [childCubes_card, Finset.sum_const, smul_eq_mul] using
        (Finset.card_biUnion_le : ((live m).biUnion childCubes).card ≤
          ∑ Q ∈ live m, (childCubes Q).card)
    refine (mul_le_mul_of_nonneg_left (show
      (((F (m + 1)).filter _).card : ℝ) ≤ ((live m).card : ℝ) * (3 : ℝ) ^ d by
        exact_mod_cast hcard) (by positivity)).trans ?_
    have hw : (0 : ℝ) < 3 ^ d := by positivity
    rw [pow_succ, mul_assoc, mul_left_comm ((3 : ℝ) ^ d)⁻¹, inv_mul_cancel₀ hw.ne', mul_one]
    refine (hl m).trans ?_
    calc
      _ = 3 * C * (3⁻¹ : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end AnomalousScaling.LocalStability
