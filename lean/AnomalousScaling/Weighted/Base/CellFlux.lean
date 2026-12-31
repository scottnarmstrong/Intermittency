module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Weighted.Defs.Window
import AnomalousScaling.Fresh.InnerBound.Flux
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Homogenization.Book.Ch01.Theorems.NormScaling
import Homogenization.Sobolev.Foundations.MeanZero
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInteriorDQ.ReflectionParentH1

/-!
# Mean gradient of a bounded Sobolev function on a cell

The face estimate used at AZ 08:375. Even reflection of the solution on the
cell allows the existing interior face bound to apply up to its boundary.
-/

public section

open MeasureTheory Homogenization Homogenization.Book Homogenization.Book.Ch02

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root
open Algsuperdiff.Section4.Support

variable {d : ℕ}

private theorem base_reflected_abs_le {n : ℤ} {u : Vec d → ℝ} {M : ℝ}
    (hu : ∀ᵐ x ∂volume.restrict (openCubeSet (originCube d n)), |u x| ≤ M) :
    ∀ᵐ x ∂volume.restrict (openCubeSet (originCube d (n + 1))),
      |cubeCoordinateFoldReflectedScalar (originCube d n) u x| ≤ M := by
  let Q := originCube d n
  rw [← Measure.restrict_congr_set (cubeFaceReflectionBlockSet_originCube_ae_eq_openCubeSet_succ d n)]
  rw [cubeFaceReflectionBlockSet_eq_iUnion_cellCube, ae_restrict_iUnion_eq, Filter.eventually_iSup]
  intro choice
  have hmp :=
    (measurePreserving_cubeFaceReflectionCellFoldMap Q choice).restrict_preimage_emb
      (measurableEmbedding_cubeFaceReflectionCellFoldMap Q choice) (openCubeSet Q)
  rw [preimage_cubeFaceReflectionCellFoldMap_openCubeSet] at hmp
  filter_upwards [hmp.quasiMeasurePreserving.ae hu,
    ae_restrict_mem (measurableSet_openCubeSet (cubeFaceReflectionCellCube Q choice))]
    with x hx hcell
  rwa [cubeCoordinateFoldReflectedScalar_eq_cellFoldMap_of_mem_cellCube _ _ _ hcell]

private theorem base_origin_abs_average_grad_le {n : ℤ}
    (u : H1Function (openCubeSet (originCube d n))) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂volume.restrict (openCubeSet (originCube d n)), |u.toFun x| ≤ M)
    (i : Fin d) :
    |volumeAverage (openCubeSet (originCube d n)) (fun x ↦ u.grad x i)| ≤
      2 * M * (3 : ℝ) ^ (-n) := by
  obtain ⟨v, hfun, hgrad⟩ := exists_cubeFaceReflectionParentH1Function_originCube u
  have hbound := frInner_abs_setIntegral_grad_le (show n < n + 1 by omega) v hM
    (hfun.symm ▸ base_reflected_abs_le hu) i
  have heq : ∫ x in openCubeSet (originCube d n), v.grad x i =
      ∫ x in openCubeSet (originCube d n), u.grad x i := by
    refine integral_congr_ae ((ae_restrict_mem (measurableSet_openCubeSet _)).mono fun x hx ↦ ?_)
    rw [hgrad]
    exact congrFun (cubeCoordinateFoldReflectedVectorField_eq_self_of_mem_openCubeSet _ _ hx) i
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have h3 : 0 < (3 : ℝ) ^ n := zpow_pos three_pos _
  rw [heq] at hbound
  unfold volumeAverage
  rw [abs_mul, volume_openCubeSet_toReal]
  change |(((3 : ℝ) ^ n) ^ d)⁻¹| * _ ≤ _
  rw [abs_of_nonneg (inv_nonneg.2 (pow_nonneg h3.le _))]
  refine (mul_le_mul_of_nonneg_left hbound (inv_nonneg.2 (pow_nonneg h3.le _))).trans_eq ?_
  have hpow : ((3 : ℝ) ^ n) ^ d = ((3 : ℝ) ^ n) ^ (d - 1) * (3 : ℝ) ^ n := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
  rw [hpow, zpow_neg]
  field_simp

/-- Subtracting a constant and translating the cell leave its mean weak
gradient unchanged. Each coordinate obeys the face-area bound. -/
theorem abs_volumeAverage_grad_le_of_ae_cellBound {n : ℤ} {y : Vec d}
    (u : H1Function (cube y n)) (c : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂volume.restrict (cube y n), |u.toFun x - c| ≤ M)
    (i : Fin d) :
    |volumeAverage (cube y n) (fun x ↦ u.grad x i)| ≤ 2 * M * (3 : ℝ) ^ (-n) := by
  have hQ : cube y n = translateSet y (openCubeSet (originCube d n)) := by
    ext x
    rw [cube, mem_translateSet_iff_sub_mem, Set.mem_vadd_set_iff_neg_vadd_mem,
      vadd_eq_add, neg_add_eq_sub]
  let w := H1Function.untranslate y (u.restrict (hQ ▸ (cube_isDomain y n).1) hQ.symm.subset)
  have hw (x : Vec d) : w.toFun x = u.toFun (x + y) := rfl
  have hgrad (x : Vec d) : w.grad x = u.grad (x + y) := rfl
  let : IsFiniteMeasure (volume.restrict (openCubeSet (originCube d n))) :=
    isFiniteMeasure_restrict.2
      (isBounded_openCubeSet (originCube d n)).measure_lt_top.ne
  let v := w.addConst (-c)
  have hp := measurePreserving_addRight_restrict_translateSet y (openCubeSet (originCube d n))
  have hv : ∀ᵐ x ∂volume.restrict (openCubeSet (originCube d n)), |v.toFun x| ≤ M := by
    have hu' : ∀ᵐ x ∂volume.restrict (translateSet y (openCubeSet (originCube d n))),
        |u.toFun x - c| ≤ M := by rw [← hQ]; exact hu
    filter_upwards [hp.quasiMeasurePreserving.ae hu'] with x hx
    simpa only [v, H1Function.addConst_apply, hw, sub_eq_add_neg] using hx
  have h := base_origin_abs_average_grad_le v hM hv i
  rw [congrArg (fun Q ↦ volumeAverage Q (fun x ↦ u.grad x i)) hQ,
    Ch01.volumeAverage_translateSet_eq_comp_addRight]
  have heq : (fun x ↦ v.grad x i) = fun x ↦ u.grad (x + y) i := by
    funext x
    rw [H1Function.grad_addConst, hgrad]
  rwa [heq] at h

private theorem base_cell_component {l n : ℤ} (hn : n ≤ l - 2)
    (u : H1Function (cube (0 : Vec d) l)) {f : Vec d → ℝ}
    (hrep : f =ᵐ[volume.restrict (cube (0 : Vec d) (l - 2))] u.toFun)
    {α L : ℝ} (hα : 0 ≤ α) (hL : 0 ≤ L)
    (hhold : HolderSeminormBoundOn (cube (0 : Vec d) (l - 2)) α L f)
    {z : Fin d → ℤ} (hz : z ∈ cellIndex d n (l - 2)) (i : Fin d) :
    let y : Vec d := (3 : ℝ) ^ n • fun j ↦ (z j : ℝ)
    |volumeAverage (cube y n) (fun x ↦ u.grad x i)| ≤
      2 * L * (3 : ℝ) ^ ((α - 1) * n) := by
  intro y
  have hsub : cube y n ⊆ cube (0 : Vec d) (l - 2) := by
    have hc : rotCube (1 : Mat d) y n ∈ triadicSubcubes 1 (0 : Vec d) (l - 2) n := by
      exact ⟨z, hz, by rw [zero_add]⟩
    simpa only [compare_rotCube_one] using subset_of_mem_triadicSubcubes hn hc
  have hw : cube (0 : Vec d) (l - 2) ⊆ cube 0 l := fun x hx ↦
    mem_cube_iff_norm_sub_lt.2 ((mem_cube_iff_norm_sub_lt.1 hx).trans_le
      (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) two_pos.le))
  have hy : y ∈ cube y n := mem_cube_iff_norm_sub_lt.2 (by rw [sub_self, norm_zero]; positivity)
  have h3 : 0 < (3 : ℝ) ^ n := zpow_pos three_pos _
  let M := L * ((3 : ℝ) ^ n) ^ α
  have hM : 0 ≤ M := mul_nonneg hL (Real.rpow_nonneg h3.le _)
  have h : ∀ (x : Vec d), x ∈ cube y n → |f x - f y| ≤ M := by
    intro x hx
    have hxy := hhold x (hsub hx) y (hsub hy)
    rw [Real.norm_eq_abs] at hxy
    exact hxy.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
      ((mem_cube_iff_norm_sub_lt.1 hx).le.trans (div_le_self h3.le one_le_two)) hα) hL)
  have hbound : ∀ᵐ x ∂volume.restrict (cube y n), |u.toFun x - f y| ≤ M := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hrep,
      ae_restrict_mem (cube_isDomain y n).1.measurableSet] with x hx hx'
    rw [← hx]
    exact h x hx'
  have hf := abs_volumeAverage_grad_le_of_ae_cellBound
    (u.restrict (cube_isDomain y n).1 (hsub.trans hw)) (f y) hM hbound i
  refine hf.trans_eq ?_
  dsimp only [M]
  rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul three_pos.le, mul_assoc (2 : ℝ),
    mul_assoc L, ← Real.rpow_add three_pos]
  push_cast
  ring_nf

/-- The Hölder estimate on the inner window bounds the observable at cell
scale, with the factor `3^{β (l - n)}` from AZ 08:375. -/
theorem windowCellMoment_le_of_baseHolder {l n : ℤ} (hn : n + 2 ≤ l)
    (u : H1Function (cube (0 : Vec d) l)) {f : Vec d → ℝ}
    (hrep : f =ᵐ[volume.restrict (cube (0 : Vec d) (l - 2))] u.toFun)
    {β K : ℝ} (hβ : β ≤ 1) (hK : 0 ≤ K) (e' : Vec d) (he : vecNorm e' ≤ 1)
    {p : ℝ} (hp : 0 ≤ p)
    (hhold : HolderSeminormBoundOn (cube (0 : Vec d) (l - 2)) (1 - β)
      (K * (3 : ℝ) ^ (β * l)) f) :
    windowCellMoment n e' p (baseWindow d l) u.grad ≤
      (2 * d * K * (3 : ℝ) ^ (β * ((l : ℝ) - n))) ^ p := by
  classical
  have hecoord (i : Fin d) : |e' i| ≤ 1 :=
    ((Real.norm_eq_abs (e' i) ▸ norm_le_pi_norm e' i).trans
      (Algsuperdiff.Frozen.Assumptions.ShellField.norm_vec_le_vecNorm e')).trans he
  let A := 2 * K * (3 : ℝ) ^ (β * ((l : ℝ) - n))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hcell (z : Fin d → ℤ) (hz : z ∈ cellIndex d n (l - 2)) :
      let y : Vec d := (3 : ℝ) ^ n • fun j ↦ (z j : ℝ)
      |vecDot e' (volumeAverageVec (cube y n) u.grad)| ≤ d * A := by
    intro y
    have h (i : Fin d) := base_cell_component (show n ≤ l - 2 by omega) u hrep
      (sub_nonneg.2 hβ) (mul_nonneg hK (Real.rpow_nonneg three_pos.le _)) hhold hz i
    unfold vecDot
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    have hsum : ∑ i : Fin d, |e' i * volumeAverageVec (cube y n) u.grad i| ≤ ∑ _ : Fin d, A := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hecoord i)).trans ((h i).trans_eq ?_)
      dsimp only [A]
      rw [← mul_assoc (2 : ℝ) K, mul_assoc (2 * K), ← Real.rpow_add three_pos]
      congr 2
      ring
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum
  have hfin := finite_cellIndex_window (d := d) (show n ≤ l - 2 by omega)
  rw [windowCellMoment, show (baseWindow d l).scale = l from rfl,
    finsum_mem_eq_finite_toFinset_sum _ hfin,
    Set.ncard_eq_toFinset_card _ hfin]
  change ((∑ z ∈ hfin.toFinset, |vecDot (matVecMul (1 : Mat d) e')
    (volumeAverageVec (rotCube 1 (0 + (3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n) u.grad)| ^ p) /
    (hfin.toFinset.card : ℝ)) ≤ _
  simp only [compare_rotCube_one, zero_add, show matVecMul (1 : Mat d) e' = e' from Matrix.one_mulVec _]
  have hAeq : (d : ℝ) * A = 2 * d * K * (3 : ℝ) ^ (β * ((l : ℝ) - n)) := by dsimp only [A]; ring
  rw [← hAeq]
  calc
    _ ≤ (∑ _ ∈ hfin.toFinset, ((d : ℝ) * A) ^ p) / (hfin.toFinset.card : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun z hz ↦
        Real.rpow_le_rpow (abs_nonneg _) (hcell z (hfin.mem_toFinset.1 hz)) hp) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      by_cases h : hfin.toFinset.card = 0
      · simp only [h, Nat.cast_zero, zero_mul, zero_div]
        exact Real.rpow_nonneg (by positivity) _
      · rw [mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast h)]

end AnomalousScaling.Weighted
