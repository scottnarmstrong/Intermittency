module

public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.Perturb.SmoothTransport
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Measurable
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.MatrixNorms
import Algsuperdiff.Section3.Provider.ErrorComparison.ToLambdasUpper
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.LocalizationFluctuationStationarity
import Algsuperdiff.Section5.Support.VecGauge
import Homogenization.Deterministic.MultiscaleQuantitiesBasic.Foundation.Geometry

/-!
# Subcube ellipticity budget for the small-perturbation estimate
-/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3.Provider.ErrorComparison
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence
  (openCubeSet_translateCube_eq_translateSet)
open Algsuperdiff.Section4.Provider.Annular (mem_descendantsAtScale_originCube_iff)
open Algsuperdiff.Section5.Support
open scoped Pointwise

namespace AnomalousScaling

variable {d : ℕ}

theorem perturb_subcube_subset (R : Mat d) (x : Vec d) {l k : ℤ} (hk : k ≤ l)
    {z : Fin d → ℤ} (hz : z ∈ cellIndex d k l) :
    rotCube R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k ⊆ rotCube R x l := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = l - n := ⟨(l - k).toNat, by omega⟩
  exact rotCube_subcube_subset R x hz

theorem perturb_nested_subcubes (R : Mat d) (x : Vec d) {l k j : ℤ}
    (hk : k ≤ l) (hj : j ≤ k) {z : Fin d → ℤ} (hz : z ∈ cellIndex d k l) :
    triadicSubcubes R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k j ⊆ triadicSubcubes R x l j := by
  rintro Q ⟨w, hw, rfl⟩
  let T : TriadicCube d := ⟨k, z⟩
  let W : TriadicCube d := ⟨j, w⟩
  let S := translateCube (descendantTranslationShift (Int.toNat (k - j)) z) W
  have hT : T = translateCube z (originCube d k) := by
    simp [T, translateCube, originCube]
  have hS : S ∈ descendantsAtScale T j := by
    rw [hT, descendantsAtScale_translateCube _ _ hj]
    exact Finset.mem_image.2 ⟨W, mem_descendantsAtScale_of_cellIndex hj hw, rfl⟩
  have hmem := mem_descendantsAtScale_trans (mem_descendantsAtScale_of_cellIndex hk hz) hS
  refine ⟨S.index, ?_, ?_⟩
  · have hh : (⟨j, S.index⟩ : TriadicCube d) = S := rfl
    exact ((mem_descendantsAtScale_originCube_iff (hj.trans hk) _).1 (hh.symm ▸ hmem)).2
  · apply congrArg (fun y ↦ rotCube R y j)
    have hzpow : (3 : ℝ) ^ j * (3 : ℝ) ^ (k - j).toNat = (3 : ℝ) ^ k := by
      rw [← zpow_natCast, ← zpow_add₀ three_pos.ne', Int.toNat_of_nonneg (sub_nonneg.2 hj)]
      congr 1
      omega
    funext i
    simp only [S, W, translateCube, descendantTranslationShift, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    push_cast
    rw [mul_add, ← mul_assoc, hzpow, add_assoc, add_comm ((3 : ℝ) ^ k * (z i : ℝ))]

/-- The distance between two points in a rotated cube has a dimensional
bound in units of its side length. -/
theorem perturb_rotCube_dist_le {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {x : Vec d} {l : ℤ} {y z : Vec d} (hy : y ∈ rotCube R x l) (hz : z ∈ rotCube R x l) :
    dist y z ≤ Real.sqrt d * (3 : ℝ) ^ l := by
  obtain ⟨u, hu, rfl⟩ := hy
  obtain ⟨v, hv, rfl⟩ := hz
  rw [dist_eq_norm, show matVecMul R u - matVecMul R v = matVecMul R (u - v) from
    (Matrix.mulVec_sub R u v).symm]
  refine (Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.norm_vec_le_vecNorm _).trans ?_
  rw [vecNorm_matVecMul_orthogonal hR]
  refine (vecNorm_le_sqrt_dim_mul_norm _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have hu' := mem_cube_iff_norm_sub_lt.1 hu
  have hv' := mem_cube_iff_norm_sub_lt.1 hv
  calc
    ‖u - v‖ = ‖(u - x) - (v - x)‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ ‖u - x‖ + ‖v - x‖ := norm_sub_le _ _
    _ ≤ _ := by linarith only [hu', hv']

/-- The inverse coarse ellipticity is controlled by the local error. -/
theorem perturb_lambda_le_error [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube R x l) a) {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    σ * (lowerEllipticity s (.finite 2) R x l a)⁻¹ ≤
      2 * (1 + homogErrorS s R x l a σ) ^ 2 := by
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
  have h := (le_max_right _ _).trans
    (max_weightedEllipticity_le_one_add_two_mul_sq_add_sqrt_two_mul (originCube d l) F hs hσ)
  have he : homogErrorS s R x l a σ = HomogenizationErrorOnCube (originCube d l) s .infinity
      (.finite 2) F (scalarMatrix σ) := homogError_eq hF ..
  rw [← lowerEllipticity_eq hF, ← he] at h
  have hE := homogErrorS_nonneg hs R x l a σ
  have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  nlinarith only [h, mul_le_mul_of_nonneg_right h2 hE, hE]

/-- Reindexing the geometric sum on a descendant charges exactly its scale gap. -/
theorem perturb_subcube_error_sq_le [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l k : ℤ} (hk : k ≤ l)
    {z : Fin d → ℤ} (hz : z ∈ cellIndex d k l) {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube R x l) a) {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    homogErrorS s R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k a σ ^ 2 ≤
      (3 : ℝ) ^ (2 * s * ((l - k : ℤ) : ℝ)) * homogErrorS s R x l a σ ^ 2 := by
  let y := x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)
  let c := 1 - (3 : ℝ) ^ (-(2 * s))
  let C := (3 : ℝ) ^ (2 * s * ((l - k : ℤ) : ℝ))
  let p : ℕ → ℕ := fun n ↦ n + (l - k).toNat
  let f (n : ℕ) := c * (3 : ℝ) ^ (-(2 * s) * (n : ℝ)) *
    sSup ((fun Q ↦ coarseJ Q a σ) '' triadicSubcubes R x l (l - n))
  let g (n : ℕ) := c * (3 : ℝ) ^ (-(2 * s) * (n : ℝ)) *
    sSup ((fun Q ↦ coarseJ Q a σ) '' triadicSubcubes R y k (k - n))
  have hc : 0 ≤ c := sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
  have hf : HasSum f (homogErrorS s R x l a σ ^ 2) := hasSum_homogErrorS_sq hR ha hs hσ
  have hg : HasSum g (homogErrorS s R y k a σ ^ 2) :=
    hasSum_homogErrorS_sq hR (perturb_elliptic_restrict ha (perturb_subcube_subset R x hk hz)) hs hσ
  have hp : Function.Injective p := fun _ _ he ↦ Nat.add_right_cancel he
  have h0 (n : ℕ) : 0 ≤ f n :=
    mul_nonneg (mul_nonneg hc (Real.rpow_nonneg three_pos.le _))
      (Real.sSup_nonneg fun _ ⟨_, _, he⟩ ↦ he ▸ coarseJ_nonneg ..)
  have hle (n : ℕ) : g n ≤ C * f (p n) := by
    have hp' : l - (p n : ℤ) = k - (n : ℤ) := by
      dsimp [p]
      rw [Int.toNat_of_nonneg (sub_nonneg.2 hk)]
      omega
    have he : C * (3 : ℝ) ^ (-(2 * s) * (p n : ℝ)) =
        (3 : ℝ) ^ (-(2 * s) * (n : ℝ)) := by
      dsimp [C, p]
      rw [Nat.cast_add, ← Int.cast_natCast ((l - k).toNat),
        Int.toNat_of_nonneg (sub_nonneg.2 hk), ← Real.rpow_add three_pos]
      congr 2
      ring
    dsimp only [g, f]
    rw [← mul_assoc, mul_left_comm C, he, hp']
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hc (Real.rpow_nonneg three_pos.le _))
    apply Real.sSup_le
    · rintro _ ⟨Q, hQ, rfl⟩
      have hfin : (triadicSubcubes R x l (k - n)).Finite := by
        refine ((finite_cellIndex d (k - n) l).image
          (fun v ↦ rotCube R (x + (3 : ℝ) ^ (k - (n : ℤ)) • fun i ↦ (v i : ℝ)) (k - n))).subset ?_
        rintro P ⟨v, hv, rfl⟩
        exact ⟨v, hv, rfl⟩
      have hB := (hfin.image (fun Q ↦ coarseJ Q a σ)).bddAbove
      exact le_csSup hB ⟨Q, perturb_nested_subcubes R x hk (by omega) hz hQ, rfl⟩
    · exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ coarseJ_nonneg ..
  rw [← hf.tsum_eq, ← hg.tsum_eq]
  exact (hg.summable.tsum_le_tsum hle ((hf.summable.comp_injective hp).mul_left _)).trans (by
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj hf.summable h0 hp)
      (Real.rpow_nonneg three_pos.le _))

end AnomalousScaling
