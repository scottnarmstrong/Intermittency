module

public import AnomalousScaling.Prelim.Pullback.Environment
public import AnomalousScaling.Model.Core.Structure
public import AnomalousScaling.Model.Core.Cells
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Model.Core.Facts
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Cell matrices under rigid motions

AZ Lemma `l.pre.pullback`(b) for the cell matrices (`sections/05-preliminaries.tex:41-46`): the
cell averages on a rotated cube and the cell matrices of a translated cube are cell matrices of the
cube `□_l` in the environment `ω^{R,y}`; their joint measurability in `(R, ω)` and the resulting
formula for the integrand of `(1.4)`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ}

/-- The Haar measure of `O(d)` is a probability measure. -/
theorem isProbabilityMeasure_haarO : IsProbabilityMeasure (haarO d) :=
  ⟨Measure.haarMeasure_self⟩

private theorem lattice_zero (n : ℤ) :
    ((3 : ℝ) ^ n • fun i : Fin d ↦ (((0 : Fin d → ℤ) i : ℤ) : ℝ)) = 0 := by
  funext i
  simp

/-- `Q_{x+□_l,y}ξ` is the average over `y + □_n` of the gradient, for the cube at the origin. -/
private theorem matVecMul_cellMatrix_zero [NeZero d] {ν : ℝ} (hν : 0 < ν) {n l : ℤ}
    (hl : n + 2 ≤ l) {y : Fin d → ℤ} (hy : y - 0 ∈ cellIndex d n (l - 2))
    (ω : ℤ → ShellField d) (ξ : Vec d)
    (hC : IsOpen (cube (0 : Vec d) l) ∧ Bornology.IsBounded (cube (0 : Vec d) l) ∧
      (cube (0 : Vec d) l).Nonempty)
    (ha : IsUniformlyElliptic (cube (0 : Vec d) l) (coeffField ν l ω)) :
    matVecMul (cellMatrix hν hl hy ω) ξ =
      volumeAverageVec (cube ((3 : ℝ) ^ n • fun i ↦ (y i : ℝ)) n)
        (solutionGrad (cube (0 : Vec d) l) hC (coeffField ν l ω) ha ξ 0) := by
  have h := (eq_cellMatrix_iff hν hl hy ω _).1 rfl ξ
  rw [h, cubeAverage]
  have key : ∀ (x : Vec d), x = 0 → ∀ (hx : IsOpen (cube x l) ∧ Bornology.IsBounded (cube x l) ∧
        (cube x l).Nonempty) (hax : IsUniformlyElliptic (cube x l) (coeffField ν l ω)),
      solutionGrad (cube x l) hx (coeffField ν l ω) hax ξ 0 =
        solutionGrad (cube (0 : Vec d) l) hC (coeffField ν l ω) ha ξ 0 := by
    rintro x rfl hx hax
    rfl
  rw [key _ (lattice_zero n)]

private theorem cell_subset_cube_zero {n l : ℤ} (hl : n + 2 ≤ l) {y : Fin d → ℤ}
    (hy : y - 0 ∈ cellIndex d n (l - 2)) :
    cube ((3 : ℝ) ^ n • fun i ↦ (y i : ℝ)) n ⊆ cube (0 : Vec d) l := by
  have h := cell_subset_cube hl hy
  rwa [lattice_zero] at h

/-- **Cell averages on a rotated cube**: `(∇F(R□_l, e, 0; a_l))_{R(y+□_n)} =
R Q_{□_l,y}(ω^{R,0}) Rᵗ e`. -/
theorem volumeAverageVec_rotCube_cell [NeZero d] {ν : ℝ} (hν : 0 < ν) {n l : ℤ}
    (hl : n + 2 ≤ l) {y : Fin d → ℤ} (hy : y - 0 ∈ cellIndex d n (l - 2))
    {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (ω : ℤ → ShellField d) (e : Vec d)
    (hU : IsOpen (rotCube R 0 l) ∧ Bornology.IsBounded (rotCube R 0 l) ∧
      (rotCube R (0 : Vec d) l).Nonempty)
    (ha : IsUniformlyElliptic (rotCube R 0 l) (coeffField ν l ω)) :
    volumeAverageVec (rotCube R ((3 : ℝ) ^ n • fun i ↦ (y i : ℝ)) n)
        (solutionGrad (rotCube R 0 l) hU (coeffField ν l ω) ha e 0) =
      matVecMul R (matVecMul (cellMatrix hν hl hy (envPull R 0 ω))
        (matVecMul (matTranspose R) e)) := by
  have hC := cube_isDomain (0 : Vec d) l
  have ha' : IsUniformlyElliptic (cube (0 : Vec d) l) (coeffField ν l (envPull R 0 ω)) :=
    coeffField_isUniformlyElliptic hν l _ hC.2.1
  have heq := rigidPull_coeffField hR 0 ν l ω
  have himage : rotCube R ((3 : ℝ) ^ n • fun i ↦ (y i : ℝ)) n =
      (fun x ↦ matVecMul R (x + 0)) '' cube ((3 : ℝ) ^ n • fun i ↦ (y i : ℝ)) n := by
    simp only [add_zero, rotCube]
  rw [matVecMul_cellMatrix_zero hν hl hy _ _ hC ha', himage,
    volumeAverageVec_solutionGrad_rigidPull hR 0 (isOpenBoundedConvexDomain_rotCube hR 0 l)
      (isOpenBoundedConvexDomain_cube_zero l) (cube_zero_eq_preimage_rotCube hR 0 l) hU hC ha
      (by rw [heq]; exact ha') e (cell_subset_cube_zero hl hy)]
  have key : ∀ (b : CoeffField d) (hb : IsUniformlyElliptic (cube (0 : Vec d) l) b),
      b = coeffField ν l (envPull R 0 ω) →
        solutionGrad (cube (0 : Vec d) l) hC b hb (matVecMul (matTranspose R) e) 0 =
          solutionGrad (cube (0 : Vec d) l) hC (coeffField ν l (envPull R 0 ω)) ha'
            (matVecMul (matTranspose R) e) 0 := by
    rintro b hb rfl
    rfl
  rw [key _ _ heq]

/-- **Translation of cell matrices**: `Q_{z+□_l,z+y}(ω) = Q_{□_l,y}(ω^{I,z})`, `z ∈ 3^n ℤ^d`. -/
theorem cellMatrix_translate [NeZero d] {ν : ℝ} (hν : 0 < ν) {n l : ℤ} (hl : n + 2 ≤ l)
    (z : Fin d → ℤ) {y : Fin d → ℤ} (hy : y - 0 ∈ cellIndex d n (l - 2))
    (hzy : z + y - z ∈ cellIndex d n (l - 2)) (ω : ℤ → ShellField d) :
    cellMatrix hν hl hzy ω =
      cellMatrix hν hl hy (envPull 1 ((3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) ω) := by
  set w : Vec d := (3 : ℝ) ^ n • fun i ↦ (z i : ℝ) with hw
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hone : ∀ v : Vec d, matVecMul (1 : Mat d) v = v := Matrix.one_mulVec
  have htr : matTranspose (1 : Mat d) = 1 := Matrix.transpose_one
  have hC := cube_isDomain (0 : Vec d) l
  have ha' : IsUniformlyElliptic (cube (0 : Vec d) l) (coeffField ν l (envPull 1 w ω)) :=
    coeffField_isUniformlyElliptic hν l _ hC.2.1
  have heq := rigidPull_coeffField h1 w ν l ω
  have hrot : rotCube (1 : Mat d) w l = cube w l := by
    rw [rotCube, show matVecMul (1 : Mat d) = id from funext hone, Set.image_id]
  have himage : cube ((3 : ℝ) ^ n • fun i ↦ ((z + y) i : ℝ)) n =
      (fun x ↦ matVecMul 1 (x + w)) '' cube ((3 : ℝ) ^ n • fun i ↦ (y i : ℝ)) n := by
    have h : ((3 : ℝ) ^ n • fun i ↦ ((z + y) i : ℝ)) =
        w + (3 : ℝ) ^ n • fun i ↦ (y i : ℝ) := by
      funext i
      simp [hw, mul_add]
    simp only [hone, h, cube, ← Set.image_vadd, Set.image_image, vadd_eq_add]
    exact Set.image_congr fun t _ ↦ by abel
  have key : ∀ (U : Set (Vec d)), U = rotCube 1 w l → ∀ (hU : IsOpen U ∧ Bornology.IsBounded U ∧
        U.Nonempty) (ha : IsUniformlyElliptic U (coeffField ν l ω)) (ξ : Vec d),
      volumeAverageVec (cube ((3 : ℝ) ^ n • fun i ↦ ((z + y) i : ℝ)) n)
          (solutionGrad U hU (coeffField ν l ω) ha ξ 0) =
        matVecMul (cellMatrix hν hl hy (envPull 1 w ω)) ξ := by
    rintro U rfl hU ha ξ
    have hb : ∀ (b : CoeffField d) (hb : IsUniformlyElliptic (cube (0 : Vec d) l) b),
        b = coeffField ν l (envPull 1 w ω) → solutionGrad (cube (0 : Vec d) l) hC b hb ξ 0 =
          solutionGrad (cube (0 : Vec d) l) hC (coeffField ν l (envPull 1 w ω)) ha' ξ 0 := by
      rintro b hb rfl
      rfl
    rw [matVecMul_cellMatrix_zero hν hl hy _ _ hC ha', himage,
      volumeAverageVec_solutionGrad_rigidPull h1 w (isOpenBoundedConvexDomain_rotCube h1 w l)
        (isOpenBoundedConvexDomain_cube_zero l) (cube_zero_eq_preimage_rotCube h1 w l) hU hC ha
        (by rw [heq]; exact ha') ξ (cell_subset_cube_zero hl hy), hone, htr, hone, hb _ _ heq]
  symm
  refine (eq_cellMatrix_iff hν hl hzy ω _).2 fun ξ ↦ ?_
  rw [cubeAverage]
  exact (key _ hrot.symm _ _ ξ).symm

/-- The pulled-back field is jointly measurable in `(R, ω)`: with the `measurable_*_of` theorems
this gives the joint measurability of `AnomalousScaling` functionals on rotated cubes. -/
theorem measurable_coeffField_envPull (ν : ℝ) (l : ℤ) (x : Vec d) (a b : Fin d) :
    Measurable fun q : Matrix.orthogonalGroup (Fin d) ℝ × (ℤ → ShellField d) ↦
      coeffField ν l (envPull q.1.1 0 q.2) x a b := by
  have hjoint : ∀ a b : Fin d, Measurable fun q : Vec d × (ℤ → ShellField d) ↦
      coeffField ν l q.2 q.1 a b := fun a b ↦
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun x ω ↦ coeffField ν l ω x a b)
      (fun ω ↦ (continuous_coeffField ν l ω).matrix_elem a b)
      fun x ↦ ((measurable_apply_entry x a b).comp
        (measurable_coeffField ν l)).stronglyMeasurable).measurable
  have hR1 : ∀ s t : Fin d, Measurable
      fun q : Matrix.orthogonalGroup (Fin d) ℝ × (ℤ → ShellField d) ↦ q.1.1 s t :=
    fun s t ↦ ((continuous_subtype_val.matrix_elem s t).measurable).comp measurable_fst
  have hpt : Measurable fun q : Matrix.orthogonalGroup (Fin d) ℝ × (ℤ → ShellField d) ↦
      matVecMul q.1.1 x :=
    ((continuous_subtype_val.matrix_mulVec continuous_const).measurable).comp measurable_fst
  have h : (fun q : Matrix.orthogonalGroup (Fin d) ℝ × (ℤ → ShellField d) ↦
        coeffField ν l (envPull q.1.1 0 q.2) x a b) =
      fun q ↦ ∑ t, ∑ s, q.1.1 s a * coeffField ν l q.2 (matVecMul q.1.1 x) s t *
        q.1.1 t b := by
    funext q
    rw [← rigidPull_coeffField q.1.2]
    simp only [rigidPull, add_zero, Matrix.mul_apply, matTranspose, Matrix.transpose_apply,
      Finset.sum_mul]
  rw [h]
  exact Finset.measurable_sum _ fun t _ ↦ Finset.measurable_sum _ fun s _ ↦
    ((hR1 s a).mul ((hjoint s t).comp (hpt.prodMk measurable_snd))).mul (hR1 t b)

/-- `(R, ω) ↦ Q_{□_l,y}(ω^{R,0})` is jointly measurable. -/
theorem measurable_cellMatrix_envPull [NeZero d] {ν : ℝ} (hν : 0 < ν) {n l : ℤ}
    (hl : n + 2 ≤ l) {y : Fin d → ℤ} (hy : y - 0 ∈ cellIndex d n (l - 2)) (i j : Fin d) :
    Measurable fun q : Matrix.orthogonalGroup (Fin d) ℝ × (ℤ → ShellField d) ↦
      cellMatrix hν hl hy (envPull q.1.1 0 q.2) i j := by
  have hC := cube_isDomain (0 : Vec d) l
  have hm := measurable_volumeAverageVec_solutionGrad
    (A := fun q : Matrix.orthogonalGroup (Fin d) ℝ × (ℤ → ShellField d) ↦
      coeffField ν l (envPull q.1.1 0 q.2)) hν hC
    (fun q ↦ (continuous_coeffField ν l _).matrix_elem) (fun q ↦ coeffField_add_swap ν l _)
    (fun x _ a b ↦ measurable_coeffField_envPull ν l x a b)
    (fun q ↦ coeffField_isUniformlyElliptic hν l _ hC.2.1)
    (basisVec j) 0 (measurableSet_cube _ n) (cell_subset_cube_zero hl hy) i
  refine (congrArg Measurable (funext fun q ↦ ?_)).mpr hm
  rw [← matVecMul_cellMatrix_zero hν hl hy]
  simp [matVecMul, basisVec_apply]

/-- The integrand of `(1.4)` in terms of the cell matrices of `□_l` in the environment
`ω^{R,0}`: `⨍_y |Qᵗ_{□_l,y}(ω^{R,0}) e' · Rᵗe|^p`. -/
theorem cellMoment_eq_cellMatrix (M : ABKModel d) [NeZero d] {n l : ℤ} (hl : n + 2 ≤ l)
    (e e' : Vec d) (p : ℝ) (R : Matrix.orthogonalGroup (Fin d) ℝ) (ω : ℤ → ShellField d)
    [Fintype (cellIndex d n (l - 2))] :
    cellMoment M n e e' p l R ω =
      (∑ y : cellIndex d n (l - 2), |vecDot (matVecMul (matTranspose
          (cellMatrix M.nu_pos hl (z := 0) (z' := y.1) (by simp) (envPull R.1 0 ω))) e')
        (matVecMul (matTranspose R.1) e)| ^ p) / Nat.card (cellIndex d n (l - 2)) := by
  have hsum : ∀ f : (Fin d → ℤ) → ℝ, (∑ᶠ y ∈ cellIndex d n (l - 2), f y) =
      ∑ y : cellIndex d n (l - 2), f y := fun f ↦ by
    rw [← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
  rw [cellMoment, hsum]
  refine congrArg₂ (· / ·) (Finset.sum_congr rfl fun y _ ↦ ?_) (by rw [Nat.card_coe_set_eq])
  refine congrArg (fun t : ℝ ↦ |t| ^ p) ?_
  have hy : y.1 - 0 ∈ cellIndex d n (l - 2) := by simp
  rw [volumeAverageVec_rotCube_cell M.nu_pos hl hy R.2, vecDot_matVecMul_orthogonal R.2]
  exact (Matrix.dotProduct_mulVec _ _ _).trans (by rw [← Matrix.mulVec_transpose]; rfl)

end AnomalousScaling
