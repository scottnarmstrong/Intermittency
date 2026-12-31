module

public import AnomalousScaling.Prelim.Defs.Error
public import Homogenization.Besov.Basic
import AnomalousScaling.Prelim.HomogDet.Besov
import Homogenization.Book.Ch02.Theorems.DeterministicIdentities
import Homogenization.Book.Ch02.Theorems.HomogenizationError.ResponseBounds
import Homogenization.Book.Ch02.Theorems.SubadditivityScaling

/-!
# ABK26's coarse-graining inequalities on rotated cubes

Clause (j) of `l.pre.homog` (`sections/05-preliminaries.tex:111`). The identities of ABK26 on
one domain, and its inequalities between multiscale quantities of one triadic cube, apply to
`R(x + □_l)` as they stand, through `responseJ_image_rigid`, `homogError_eq`,
`lowerEllipticity_eq` and `upperEllipticity_eq`. Stated here are the two which involve the
subcubes of a rotated cube: subadditivity (2.15) and the bound on a subcube (2.55).
-/

public section

open MeasureTheory Homogenization Homogenization.Book Homogenization.Book.Ch02
open scoped Pointwise

namespace AnomalousScaling

variable {d : ℕ}

/-- (2.15) for ABK26's one-cube block maximum and the descendants of a triadic cube. -/
theorem normalizedBlockResponseMax_le_descendantsAverage [NeZero d] (F : TriadicCoeffFamily d)
    (Q : TriadicCube d) (j : ℕ) (a0 : Mat d) :
    normalizedBlockResponseMax Q F a0 ≤
      descendantsAverage Q j fun P ↦ normalizedBlockResponseMax P F a0 := by
  classical
  have h0 : 0 ≤ descendantsAverage Q j fun P ↦ normalizedBlockResponseMax P F a0 :=
    descendantsAverage_nonneg _ _ _ fun P _ ↦ normalizedBlockResponseMax_nonneg ..
  refine Real.sSup_le ?_ h0
  rintro m ⟨e, he, rfl⟩
  generalize hX : ofFullBlockVec (Matrix.mulVec (Ch02.constantFullBlockMatrixInvSqrt a0) e) = X
  generalize hY : ofFullBlockVec (Matrix.mulVec (Ch02.constantFullBlockMatrixSqrt a0) e) = Y
  have hcell : ∀ i : (descendantsDomainPartition Q j).Cell,
      CoeffOn.RestrictsTo (F.coeffOn Q) (F.coeffOn i.1) := fun i ↦
    F.restrictsTo_of_subset (by
      simpa only [cubeDomain_coe] using openCubeSet_subset_of_mem_descendantsAtDepth i.2)
  have hbl : ∀ P : TriadicCube d,
      doubledResponseJ (cubeDomain P) (F.coeffOn P) X Y ≤ normalizedBlockResponseMax P F a0 :=
    fun P ↦ le_csSup (normalizedBlockResponseValueSet_bddAbove_of_mem_descendantsAtScale F a0
      (show P ∈ descendantsAtScale P P.scale by simp)) ⟨e, he, by rw [hX, hY]⟩
  have hsplit : ∀ (U : Domain d) (b : CoeffOn U), doubledResponseJ U b X Y =
      (1 / 2 : ℝ) * responseJ U b (X.1 - Y.2) (Y.1 - X.2) +
        (1 / 2 : ℝ) * responseJ U b.transpose (Y.2 + X.1) (Y.1 + X.2) := fun U b ↦
    doubledResponseJ_eq_half_responseJ_adjoint_sum U b X.1 Y.2 X.2 Y.1
  have h1 := (responseSubadditivityAndScalingTheory (cubeDomain Q)
    (F.coeffOn Q)).responseJ_subadditive (descendantsDomainPartition Q j)
    (fun i ↦ F.coeffOn i.1) hcell (X.1 - Y.2) (Y.1 - X.2)
  have h2 := (responseSubadditivityAndScalingTheory (cubeDomain Q)
    (F.coeffOn Q).transpose).responseJ_subadditive (descendantsDomainPartition Q j)
    (fun i ↦ (F.coeffOn i.1).transpose) (fun i ↦ (hcell i).transpose)
    (Y.2 + X.1) (Y.1 + X.2)
  rw [hsplit]
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
    (mul_le_mul_of_nonneg_left h2 (by norm_num))).trans ?_
  simp only [DomainPartition.weightedAverage, descendantsDomainPartition, descendantsAverage,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [← Finset.sum_attach (descendantsAtDepth Q j)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Fintype.card_coe, mul_left_comm (1 / 2 : ℝ), mul_left_comm (1 / 2 : ℝ), ← mul_add]
  exact mul_le_mul_of_nonneg_left ((hsplit _ _).symm.le.trans (hbl i.1)) (by positivity)

private theorem rotCube_eq_image_vadd (R : Mat d) (x : Vec d) {k : ℤ} (z : Fin d → ℤ) :
    rotCube R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k =
      matVecMul R '' (x +ᵥ openCubeSet (⟨k, z⟩ : TriadicCube d)) := by
  rw [openCubeSet_eq_cube]
  simp only [rotCube, cube, vadd_vadd]

private theorem injOn_rotSubcube {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Vec d) (k : ℤ) (S : Set (Fin d → ℤ)) :
    Set.InjOn (fun z : Fin d → ℤ ↦ rotCube R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k) S := by
  intro z _ z' _ h
  have h3 : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos three_pos _
  have h0 : (0 : Vec d) ∈ openCubeSet (originCube d k) := by
    rw [mem_openCubeSet_originCube_iff]
    exact fun i ↦ by constructor <;> simp [h3]
  have hmem : matVecMul R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) ∈
      rotCube R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k :=
    Set.mem_image_of_mem _ ⟨0, h0, add_zero _⟩
  rw [show rotCube R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k =
    rotCube R (x + (3 : ℝ) ^ k • fun i ↦ (z' i : ℝ)) k from h] at hmem
  obtain ⟨w, ⟨t, ht, rfl⟩, hw⟩ := hmem
  have hinj : Function.Injective (matVecMul R) := fun u v huv ↦ by
    have := congrArg (matVecMul (matTranspose R)) huv
    rwa [matVecMul_transpose_matVecMul hR, matVecMul_transpose_matVecMul hR] at this
  have hpt := hinj hw
  funext i
  rw [mem_openCubeSet_originCube_iff] at ht
  have hi := congrFun hpt i
  simp only [vadd_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
  have hti : t i = (3 : ℝ) ^ k * ((z i : ℝ) - z' i) := by linear_combination hi
  have hlt : |(z i : ℝ) - z' i| < 1 := by
    have h := ht i
    rw [hti] at h
    rw [abs_lt]
    constructor <;> nlinarith [h.1, h.2]
  have : |z i - z' i| < 1 := by exact_mod_cast hlt
  exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 this)

/-- **ABK26 (2.15) on rotated cubes**: `𝔍` of a rotated cube is at most the average of `𝔍` over
its triadic subcubes `n` generations down. -/
theorem coarseJ_rotCube_le_average [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {k : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube R x k) a) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    coarseJ (rotCube R x k) a σ ≤
      (∑ᶠ Q' ∈ triadicSubcubes R x k (k - n), coarseJ Q' a σ) / 3 ^ (d * n) := by
  have hF := isFamilyOn_cubeFamily (exists_isFamilyOn_rigidPull hR ha)
  obtain ⟨F, hFdef⟩ : ∃ F, F = cubeFamily k (rigidPull R x a) := ⟨_, rfl⟩
  rw [← hFdef] at hF
  have hk : k - (n : ℤ) ≤ k := by lia
  have hD : descendantsAtScale (originCube d k) (k - n) =
      descendantsAtDepth (originCube d k) n := by
    rw [descendantsAtScale_eq_descendantsAtDepth (originCube d k)
      (show k - (n : ℤ) ≤ (originCube d k).scale from hk)]
    congr 1
    change (k - (k - (n : ℤ))).toNat = n
    lia
  have hcube : ∀ (j : ℤ) (z : Fin d → ℤ), j ≤ k →
      (⟨j, z⟩ : TriadicCube d) ∈ descendantsAtScale (originCube d k) j →
      coarseJ (rotCube R (x + (3 : ℝ) ^ j • fun i ↦ (z i : ℝ)) j) a σ =
        normalizedBlockResponseMax ⟨j, z⟩ F (σ • (1 : Mat d)) := fun j z hj hz ↦ by
    rw [rotCube_eq_image_vadd, coarseJ_image_rigid hR,
      normalizedBlockResponseMax_eq_coarseJ F _ hσ, coarseJ_congr_ae (hF.coeffOn_aeeq hj hz)]
  have hroot : coarseJ (rotCube R x k) a σ =
      normalizedBlockResponseMax (originCube d k) F (σ • (1 : Mat d)) := by
    have h := hcube k 0 le_rfl
      (show originCube d k ∈ descendantsAtScale (originCube d k) (originCube d k).scale by simp)
    have h0 : x + (3 : ℝ) ^ k • (fun i ↦ (((0 : Fin d → ℤ) i : ℤ) : ℝ)) = x := by
      funext i
      simp
    rwa [h0] at h
  have himg : triadicSubcubes R x k (k - n) =
      (fun z : Fin d → ℤ ↦ rotCube R (x + (3 : ℝ) ^ (k - n) • fun i ↦ (z i : ℝ)) (k - n)) ''
        cellIndex d (k - n) k := by
    ext Q
    simp only [triadicSubcubes, Set.mem_ofPred_eq, Set.mem_image, eq_comm]
  have hsum : ∑ᶠ Q' ∈ triadicSubcubes R x k (k - n), coarseJ Q' a σ =
      ∑ P ∈ descendantsAtDepth (originCube d k) n,
        normalizedBlockResponseMax P F (σ • (1 : Mat d)) := by
    rw [himg, finsum_mem_image (injOn_rotSubcube hR x _ _), ← hD,
      sum_descendantsAtScale_originCube hk]
    exact finsum_mem_congr rfl fun z hz ↦
      hcube _ z hk (mem_descendantsAtScale_of_cellIndex hk hz)
  rw [hroot, hsum]
  refine (normalizedBlockResponseMax_le_descendantsAverage F _ n _).trans_eq ?_
  rw [descendantsAverage, descendantsAtDepth_card, ← pow_mul, inv_mul_eq_div]
  push_cast
  rfl

/-- **ABK26 (2.55) on rotated cubes**, for `ℰ_s = ℰ_{s,∞,2}`. -/
theorem homogErrorS_subcube_le [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube R x l) a) {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) (N : ℕ)
    {z : Fin d → ℤ} (hz : z ∈ cellIndex d (l - N) l) :
    homogErrorS s R (x + (3 : ℝ) ^ (l - N) • fun i ↦ (z i : ℝ)) (l - N) a σ ≤
      (3 : ℝ) ^ (s * N) * homogErrorS s R x l a σ := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = l - N := ⟨_, rfl⟩
  rw [← hk] at hz ⊢
  obtain ⟨y, hy⟩ : ∃ y : Vec d, y = x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ) := ⟨_, rfl⟩
  rw [← hy]
  have hkl : k ≤ l := by lia
  have hsub : rotCube R y k ⊆ rotCube R x l := by
    subst hk hy
    exact rotCube_subcube_subset R x hz
  have ha' : IsUniformlyElliptic (rotCube R y k) a := by
    obtain ⟨h1, lam, hlam, h2⟩ := ha
    exact ⟨fun i j ↦ (h1 i j).mono_measure (Measure.restrict_mono hsub le_rfl), lam, hlam,
      ae_restrict_of_ae_restrict_of_subset hsub h2⟩
  have h := hasSum_homogErrorS_sq hR ha hs hσ
  have h' := hasSum_homogErrorS_sq hR ha' hs hσ
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, S = fun n : ℕ ↦
      sSup ((fun Q ↦ coarseJ Q a σ) '' triadicSubcubes R x l (l - n)) := ⟨_, rfl⟩
  have hS0 : ∀ n, 0 ≤ S n := fun n ↦ by
    rw [hS]
    exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ coarseJ_nonneg ..
  have hbdd : ∀ m : ℤ, m ≤ l →
      BddAbove ((fun Q ↦ coarseJ Q a σ) '' triadicSubcubes R x l m) := fun m hm ↦ by
    refine Set.Finite.bddAbove (Set.Finite.image _ ?_)
    refine ((finite_cellIndex_of_le (d := d) hm).image
      fun w ↦ rotCube R (x + (3 : ℝ) ^ m • fun i ↦ (w i : ℝ)) m).subset ?_
    rintro Q ⟨w, hw, rfl⟩
    exact ⟨w, hw, rfl⟩
  have hle : ∀ n : ℕ, sSup ((fun Q ↦ coarseJ Q a σ) '' triadicSubcubes R y k (k - n)) ≤
      S (n + N) := fun n ↦ by
    refine Real.sSup_le ?_ (hS0 _)
    rintro _ ⟨Q, ⟨w, hw, rfl⟩, rfl⟩
    have hm : l - ((n + N : ℕ) : ℤ) = k - n := by
      push_cast
      lia
    rw [hS]
    simp only [hm]
    refine le_csSup (hbdd _ (by lia)) ⟨_, ⟨(3 : ℤ) ^ n • z + w, ?_, ?_⟩, rfl⟩
    all_goals
      have hpt : (3 : ℝ) ^ (k - n) • (fun i ↦ ((((3 : ℤ) ^ n • z + w) i : ℤ) : ℝ)) =
          ((3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) + (3 : ℝ) ^ (k - n) • fun i ↦ (w i : ℝ) := by
        have h3 : (3 : ℝ) ^ (k - n) * 3 ^ n = (3 : ℝ) ^ k := by
          rw [← zpow_natCast (3 : ℝ) n, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), sub_add_cancel]
        funext i
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
          Int.cast_pow, Int.cast_ofNat, ← h3]
        ring
    · change (3 : ℝ) ^ (k - n) • (fun i ↦ ((((3 : ℤ) ^ n • z + w) i : ℤ) : ℝ)) ∈
        openCubeSet (originCube d l)
      rw [hpt]
      refine openCubeSet_subset_of_mem_descendantsAtScale hkl
        (mem_descendantsAtScale_of_cellIndex hkl hz) ?_
      rw [openCubeSet_eq_cube]
      exact ⟨_, hw, rfl⟩
    · rw [hy, hpt, add_assoc]
  have hshift : HasSum (fun n : ℕ ↦ (1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (-(2 * s) * n) *
        S (n + N))
      ((3 : ℝ) ^ (2 * s * N) * ∑' n : ℕ, (1 - (3 : ℝ) ^ (-(2 * s))) *
        (3 : ℝ) ^ (-(2 * s) * ((n + N : ℕ) : ℝ)) * S (n + N)) ∧
      ∑' n : ℕ, (1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (-(2 * s) * ((n + N : ℕ) : ℝ)) *
        S (n + N) ≤ homogErrorS s R x l a σ ^ 2 := by
    have h1 : HasSum (fun n : ℕ ↦ (1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (-(2 * s) * n) * S n)
        (homogErrorS s R x l a σ ^ 2) := by
      rw [hS]
      exact h
    have htail := (summable_nat_add_iff N).2 h1.summable
    refine ⟨?_, ?_⟩
    · refine (htail.hasSum.mul_left ((3 : ℝ) ^ (2 * s * N))).congr_fun fun n ↦ ?_
      rw [← mul_assoc, mul_left_comm ((3 : ℝ) ^ (2 * s * N)), ← Real.rpow_add three_pos]
      congr 3
      push_cast
      ring
    · rw [← h1.tsum_eq, ← h1.summable.sum_add_tsum_nat_add N]
      refine le_add_of_nonneg_left (Finset.sum_nonneg fun n _ ↦ mul_nonneg (mul_nonneg ?_ ?_)
        (hS0 n))
      · exact sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
      · exact Real.rpow_nonneg three_pos.le _
  have hsq : homogErrorS s R y k a σ ^ 2 ≤
      ((3 : ℝ) ^ (s * N) * homogErrorS s R x l a σ) ^ 2 := by
    rw [mul_pow, ← Real.rpow_mul_natCast three_pos.le,
      show s * N * ((2 : ℕ) : ℝ) = 2 * s * N by push_cast; ring]
    refine (hasSum_le (fun n ↦ ?_) h' hshift.1).trans
      (mul_le_mul_of_nonneg_left hshift.2 (Real.rpow_nonneg three_pos.le _))
    refine mul_le_mul_of_nonneg_left (hle n) (mul_nonneg ?_ (Real.rpow_nonneg three_pos.le _))
    exact sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.rpow_nonneg three_pos.le _) (homogErrorS_nonneg hs ..)) hsq

end AnomalousScaling
