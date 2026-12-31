module

public import AnomalousScaling.Prelim.Defs.Weighted
import AnomalousScaling.Model.CellPartition.Basic

/-!
# Subdivision of the triadic subcubes of a rotated cube

The triadic subcubes of a rotated cube do not depend on the way the cube is written, and the
subcubes of all scales of a rotated cube form a family closed under subdivision
(`sections/05-preliminaries.tex:129-133`).
-/

public section

open MeasureTheory Homogenization
open scoped Pointwise

namespace AnomalousScaling.Root

variable {d : ℕ}

theorem rootNear_mem_cube_iff {x y : Vec d} {l : ℤ} :
    y ∈ cube x l ↔ ∀ i, |y i - x i| < (3 : ℝ) ^ l / 2 := by
  rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply, neg_add_eq_sub, abs_lt]
  constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]

/-! ### Two ways of writing a rotated cube -/

/-- If `R(x + □_k) ⊆ S(y + □_k)` with `R, S` orthogonal, then `T = Sᵗ R` maps `x` to `y` and is
a signed permutation matrix. -/
private theorem rootNear_signedPerm {R S : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hS : S ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x y : Vec d} {k : ℤ}
    (h : rotCube R x k ⊆ rotCube S y k) :
    matVecMul (S.transpose * R) x = y ∧
      ∀ i, ∃ j, |(S.transpose * R) i j| = 1 ∧ ∀ j' ≠ j, (S.transpose * R) i j' = 0 := by
  set T := S.transpose * R with hT
  have hTT : T * T.transpose = 1 := by
    have h1 : R * R.transpose = 1 := (Matrix.mem_orthogonalGroup_iff _ _).1 hR
    have h2 : S.transpose * S = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 hS
    rw [hT, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc R, h1, Matrix.one_mul, h2]
  set r : ℝ := (3 : ℝ) ^ k / 2 with hr
  have hr0 : 0 < r := div_pos (zpow_pos three_pos _) two_pos
  have hmem : ∀ p : Vec d, (∀ j, |p j| < r) →
      ∀ i, |(matVecMul T x i - y i) + matVecMul T p i| < r := by
    intro p hp i
    have hxp : x + p ∈ cube x k := rootNear_mem_cube_iff.2 fun j ↦ by simpa using hp j
    obtain ⟨q, hq, hqe⟩ := h ⟨x + p, hxp, rfl⟩
    have hq' : matVecMul T (x + p) = q := by
      have h2 : S.transpose * S = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 hS
      change T.mulVec (x + p) = q
      have hqe' : S.mulVec q = R.mulVec (x + p) := hqe
      rw [hT, ← Matrix.mulVec_mulVec, ← hqe', Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
    have := rootNear_mem_cube_iff.1 hq i
    rw [← hq'] at this
    have hadd : matVecMul T (x + p) = matVecMul T x + matVecMul T p := Matrix.mulVec_add T x p
    rw [hadd, Pi.add_apply] at this
    rwa [sub_add_eq_add_sub]
  have hrow : ∀ i, ∑ j, T i j ^ 2 = 1 := fun i ↦ by
    have := congrFun₂ hTT i i
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← pow_two] using this
  have hle1 : ∀ i j, |T i j| ≤ 1 := fun i j ↦ by
    refine (sq_le_one_iff_abs_le_one _).1 ((Finset.single_le_sum (f := fun j ↦ T i j ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans (hrow i).le)
  have hsq : ∀ i j, T i j ^ 2 ≤ |T i j| := fun i j ↦ by
    rw [← sq_abs, pow_two]
    exact mul_le_of_le_one_left (abs_nonneg _) (hle1 i j)
  set N : Fin d → ℝ := fun i ↦ ∑ j, |T i j| with hN
  have hN1 : ∀ i, 1 ≤ N i := fun i ↦ (hrow i).ge.trans (Finset.sum_le_sum fun j _ ↦ hsq i j)
  have hbound : ∀ i, ∀ t, 0 ≤ t → t < r → |matVecMul T x i - y i| + t * N i < r := by
    intro i t ht htr
    set p : Vec d := fun j ↦ if 0 ≤ T i j then t else -t with hp
    have hpj : ∀ j, |p j| < r := fun j ↦ by
      simp only [hp]
      split_ifs <;> simpa [abs_of_nonneg ht] using htr
    have hTp : matVecMul T p i = t * N i := by
      change ∑ j, T i j * p j = _
      rw [hN, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [hp]
      split_ifs with h0
      · rw [abs_of_nonneg h0, mul_comm]
      · rw [abs_of_neg (not_le.1 h0)]
        ring
    have h1 := abs_lt.1 (hmem p hpj i)
    have h2 := abs_lt.1 (hmem (-p) (fun j ↦ by simpa using hpj j) i)
    have hneg : matVecMul T (-p) i = -(t * N i) := by
      rw [show matVecMul T (-p) = -matVecMul T p from Matrix.mulVec_neg p T, Pi.neg_apply, hTp]
    rw [hTp] at h1
    rw [hneg] at h2
    rcases abs_cases (matVecMul T x i - y i) with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he]
    · linarith only [h1.2]
    · linarith only [h2.1]
  have hδ : ∀ i, matVecMul T x i - y i = 0 := fun i ↦ by
    by_contra hne
    have hpos := abs_pos.2 hne
    have h0 := hbound i 0 le_rfl hr0
    rw [zero_mul, add_zero] at h0
    have h1 := hbound i (r - |matVecMul T x i - y i|) (sub_nonneg.2 h0.le) (by linarith only [hpos])
    have h2 := le_mul_of_one_le_right (sub_nonneg.2 h0.le) (hN1 i)
    linarith only [h1, h2]
  have hNle : ∀ i, N i ≤ 1 := fun i ↦ by
    by_contra hlt
    have hlt' := not_le.1 hlt
    have hNpos : 0 < N i := zero_lt_one.trans hlt'
    have h1 := hbound i (r / N i) (div_nonneg hr0.le hNpos.le) (div_lt_self hr0 hlt')
    rw [hδ i, abs_zero, zero_add, div_mul_cancel₀ _ hNpos.ne'] at h1
    exact lt_irrefl _ h1
  refine ⟨funext fun i ↦ sub_eq_zero.1 (hδ i), fun i ↦ ?_⟩
  have h01 : ∀ j, T i j ≠ 0 → |T i j| = 1 := fun j hj ↦ by
    have hz : ∑ j, (|T i j| - T i j ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, hrow i]
      exact sub_eq_zero.2 (le_antisymm (hNle i) (hN1 i))
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.2 (hsq i j)).1 hz j
      (Finset.mem_univ j)
    rw [← sq_abs, sub_eq_zero, pow_two] at this
    exact mul_left_cancel₀ (abs_ne_zero.2 hj) ((mul_one _).trans this).symm
  obtain ⟨j, hj⟩ : ∃ j, T i j ≠ 0 := by
    by_contra h0
    push Not at h0
    have := hrow i
    simp [h0] at this
  refine ⟨j, h01 j hj, fun j' hj' ↦ ?_⟩
  by_contra h0
  have h2 : |T i j| + |T i j'| ≤ N i := by
    rw [← Finset.sum_pair (f := fun j ↦ |T i j|) hj'.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
  rw [h01 j hj, h01 j' h0] at h2
  linarith only [h2, hNle i]

/-- The triadic subcubes of a rotated cube do not depend on the way the cube is written. -/
theorem rootNear_triadicSubcubes_subset {R S : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hS : S ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {x y : Vec d} {k : ℤ} (h : rotCube R x k = rotCube S y k) (k' : ℤ) :
    triadicSubcubes R x k k' ⊆ triadicSubcubes S y k k' := by
  obtain ⟨hTx, hT⟩ := rootNear_signedPerm hR hS h.subset
  obtain ⟨-, hT'⟩ := rootNear_signedPerm hS hR h.symm.subset
  have hR2 : R * R.transpose = 1 := (Matrix.mem_orthogonalGroup_iff _ _).1 hR
  have hS2 : S * S.transpose = 1 := (Matrix.mem_orthogonalGroup_iff _ _).1 hS
  set T := S.transpose * R with hTdef
  set T' := R.transpose * S with hT'def
  have hTT' : T * T' = 1 := by
    rw [hTdef, hT'def, Matrix.mul_assoc, ← Matrix.mul_assoc R, hR2, Matrix.one_mul,
      (Matrix.mem_orthogonalGroup_iff' _ _).1 hS]
  -- a signed permutation matrix preserves the sup bounds
  have hsup : ∀ A : Mat d, (∀ i, ∃ j, |A i j| = 1 ∧ ∀ j' ≠ j, A i j' = 0) →
      ∀ (p : Vec d) (ρ : ℝ), (∀ j, |p j| < ρ) → ∀ i, |matVecMul A p i| < ρ := by
    intro A hA p ρ hp i
    obtain ⟨j, hj, h0⟩ := hA i
    have : matVecMul A p i = A i j * p j := by
      refine Finset.sum_eq_single j (fun j' _ hj' ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j) h)
      rw [h0 j' hj', zero_mul]
    rw [this, abs_mul, hj, one_mul]
    exact hp j
  have hcube : ∀ A : Mat d, (∀ i, ∃ j, |A i j| = 1 ∧ ∀ j' ≠ j, A i j' = 0) →
      ∀ (a : Vec d) (m : ℤ), matVecMul A '' cube a m ⊆ cube (matVecMul A a) m := by
    rintro A hA a m _ ⟨p, hp, rfl⟩
    refine rootNear_mem_cube_iff.2 fun i ↦ ?_
    have hsub : matVecMul A p i - matVecMul A a i = matVecMul A (p - a) i := by
      rw [show matVecMul A (p - a) = matVecMul A p - matVecMul A a from Matrix.mulVec_sub A p a]
      rfl
    rw [hsub]
    exact hsup A hA (p - a) _ (fun j ↦ rootNear_mem_cube_iff.1 hp j) i
  have himage : ∀ (a : Vec d) (m : ℤ), matVecMul T '' cube a m = cube (matVecMul T a) m := by
    refine fun a m ↦ (hcube T hT a m).antisymm fun q hq ↦ ?_
    have h1 : ∀ v, matVecMul T (matVecMul T' v) = v := fun v ↦ by
      change T.mulVec (T'.mulVec v) = v
      rw [Matrix.mulVec_mulVec, hTT', Matrix.one_mulVec]
    have h2 : matVecMul T' (matVecMul T a) = a := by
      change T'.mulVec (T.mulVec a) = a
      rw [Matrix.mulVec_mulVec, mul_eq_one_comm.1 hTT', Matrix.one_mulVec]
    have h3 := hcube T' hT' (matVecMul T a) m ⟨q, hq, rfl⟩
    rw [h2] at h3
    exact ⟨_, h3, h1 q⟩
  rintro _ ⟨z, hz, rfl⟩
  have hint : ∀ i, ∃ n : ℤ, (n : ℝ) = matVecMul T (fun j ↦ (z j : ℝ)) i := fun i ↦ by
    have hentry : ∀ j, ∃ n : ℤ, (n : ℝ) = T i j := fun j ↦ by
      obtain ⟨j₀, hj₀, h0⟩ := hT i
      by_cases hj : j = j₀
      · subst hj
        rcases abs_cases (T i j) with ⟨he, _⟩ | ⟨he, _⟩
        · exact ⟨1, by rw [Int.cast_one, ← he, hj₀]⟩
        · exact ⟨-1, by rw [Int.cast_neg, Int.cast_one, ← hj₀, he, neg_neg]⟩
      · exact ⟨0, by rw [Int.cast_zero, h0 j hj]⟩
    choose n hn using hentry
    refine ⟨∑ j, n j * z j, ?_⟩
    change _ = ∑ j, T i j * (z j : ℝ)
    push_cast
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hn j]
  choose w hw using hint
  have hwz : ((3 : ℝ) ^ k' • fun i ↦ (w i : ℝ)) =
      matVecMul T ((3 : ℝ) ^ k' • fun i ↦ (z i : ℝ)) := by
    rw [show matVecMul T ((3 : ℝ) ^ k' • fun i ↦ (z i : ℝ)) =
      (3 : ℝ) ^ k' • matVecMul T (fun i ↦ (z i : ℝ)) from Matrix.mulVec_smul T _ _]
    exact congrArg _ (funext hw)
  refine ⟨w, ?_, ?_⟩
  · change _ ∈ openCubeSet (originCube d k)
    have hz' : ((3 : ℝ) ^ k' • fun i ↦ (z i : ℝ)) ∈ cube (0 : Vec d) k := by
      rw [cube, zero_vadd]
      exact hz
    have h0 : matVecMul T (0 : Vec d) = 0 := Matrix.mulVec_zero T
    have := hcube T hT 0 k ⟨_, hz', rfl⟩
    rwa [h0, cube, zero_vadd, ← hwz] at this
  · have hST : ∀ v, matVecMul S (matVecMul T v) = matVecMul R v := fun v ↦ by
      change S.mulVec (T.mulVec v) = R.mulVec v
      rw [Matrix.mulVec_mulVec, hTdef, ← Matrix.mul_assoc, hS2, Matrix.one_mul]
    have hadd : matVecMul T (x + (3 : ℝ) ^ k' • fun i ↦ (z i : ℝ)) =
        y + (3 : ℝ) ^ k' • fun i ↦ (w i : ℝ) := by
      rw [show ∀ u v, matVecMul T (u + v) = matVecMul T u + matVecMul T v from
        Matrix.mulVec_add T, hTx, hwz]
    rw [rotCube, rotCube, ← hadd, ← himage, Set.image_image]
    exact Set.image_congr fun v _ ↦ (hST v).symm

end AnomalousScaling.Root

namespace AnomalousScaling.Weighted

variable {d : ℕ}

private theorem sharedNested_subcubes (R : Mat d) (x : Vec d) {l k j : ℤ} (hk : k ≤ l) (hj : j ≤ k)
    {z : Fin d → ℤ} (hz : z ∈ cellIndex d k l) :
    triadicSubcubes R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k j ⊆ triadicSubcubes R x l j := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨m, hm⟩ := Int.le.dest hj
  have he : ((3 : ℝ) ^ j • fun i ↦ (((3 : ℤ) ^ m * z i + w i : ℤ) : ℝ)) =
      ((3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) + (3 : ℝ) ^ j • fun i ↦ (w i : ℝ) := by
    funext i
    simp only [← hm, zpow_add₀ (three_ne_zero' ℝ), zpow_natCast, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    push_cast
    ring
  refine ⟨fun i ↦ 3 ^ m * z i + w i, ?_, by rw [he, add_assoc]⟩
  have h : ((3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) + ((3 : ℝ) ^ j • fun i ↦ (w i : ℝ)) ∈
      cube (0 : Vec d) l := by
    refine (cube_cellPartition hk (0 : Vec d)).2.1 z hz (Root.rootNear_mem_cube_iff.2 fun i ↦ ?_)
    have hw' : ((3 : ℝ) ^ j • fun i ↦ (w i : ℝ)) ∈ cube (0 : Vec d) k := by
      rw [cube, zero_vadd]
      exact hw
    simpa only [Pi.add_apply, zero_add, add_sub_cancel_left, Pi.zero_apply, sub_zero] using
      Root.rootNear_mem_cube_iff.1 hw' i
  rw [cube, zero_vadd, ← he] at h
  exact h

/-- The subcubes of a rotated cube form a family which is closed under subdivision, for every
presentation of its cubes. -/
theorem isSubdivisionClosed_subcubeFamily [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (t : ℤ) :
    IsSubdivisionClosed (subcubeFamily R x t) := by
  intro k R' hR' y hmem m hm Q' hQ'
  have hkt : k ≤ t := by
    by_contra h
    simp only [subcubeFamily, ite_eq_right h, Set.mem_empty_iff_false] at hmem
  rw [subcubeFamily, ite_eq_left hkt] at hmem
  rw [subcubeFamily, ite_eq_left (hm.trans hkt)]
  obtain ⟨z, hz, he⟩ := hmem
  exact sharedNested_subcubes R x hkt hm hz (Root.rootNear_triadicSubcubes_subset hR' hR he m hQ')

end AnomalousScaling.Weighted
