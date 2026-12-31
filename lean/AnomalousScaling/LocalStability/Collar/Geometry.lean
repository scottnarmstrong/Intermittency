module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.subcubeIndex
public import AnomalousScaling.LocalStability.Defs.Region
public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Root.Defs.Windows
import AnomalousScaling.LocalStability.Whitney.Geometry
import AnomalousScaling.LocalStability.Whitney.Packing
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.Defs.Pythagoras

/-!
# The cubes of the collar proof

The inclusions used in Steps 2 and 3 of AZ Lemma `l.loc.collar`
(`sections/12-local-stability.tex:431-453`), and the comparison of oscillations on nested cubes
("volume comparison"); also the position of the roots `(v, L')`, for the children `v` of the
window of the grandchild.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open AnomalousScaling.LocalStability.Whitney

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

/-- Volume comparison: `M(x + □_l; F) ≤ 3^{(1 + d/2)(k - l)} M(y + □_k; F)` for nested cubes. -/
theorem collar_cubeOscillation_le {x y : Vec d} {l k : ℤ} (h : cube x l ⊆ cube y k)
    {F : Vec d → ℝ} (hF : MemLp F 2 (volume.restrict (cube y k))) :
    cubeOscillation (cube x l) l F ≤
      (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((k : ℝ) - l)) * cubeOscillation (cube y k) k F := by
  rw [← TwoLevel.three_zpow_mul_sqrt_volume_cube y x k l]
  exact TwoLevel.cubeOscillation_le_of_subset_box (TwoLevel.isBox_cube y k)
    (TwoLevel.isBox_cube x l) h hF

private theorem collar_cube_subset {x y : Vec d} {l k : ℤ} {a : ℝ}
    (hx : ‖x - y‖ ≤ a) (h : a + (3 : ℝ) ^ l / 2 ≤ (3 : ℝ) ^ k / 2) : cube x l ⊆ cube y k :=
  fun w hw ↦ by
    rw [mem_cube_iff_norm_sub_lt] at hw ⊢
    exact (norm_sub_le_norm_sub_add_norm_sub w x y).trans_lt (by linarith only [hw, hx, h])

/-- `3^{a₁} ≥ 729 √d`. -/
private theorem collar_three_farOffset [NeZero d] :
    729 * Real.sqrt d ≤ (3 : ℝ) ^ farOffset d := by
  have hd : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos d)
  have h : Real.sqrt d ≤ (3 : ℝ) ^ ⌈Real.logb 3 (Real.sqrt d)⌉ := by
    rw [← Real.rpow_intCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) hd).1 (Int.le_ceil _)
  rw [farOffset, zpow_add₀ (three_ne_zero' ℝ)]
  exact mul_le_mul (by norm_num) h hd.le (by positivity)

/-- A cube of side at most `3^{L' + 3}` with centre within `(1 + 6√d) 3^{L'}` of `z'` lies in
the collar cube `z' + □_{L^♯}`. -/
private theorem collar_subset_far [NeZero d] (hd : 2 ≤ d) {x z' : Vec d} {l L' : ℤ} {a : ℝ}
    (hx : ‖x - z'‖ ≤ (1 + 6 * Real.sqrt d) * (3 : ℝ) ^ L')
    (hl : (3 : ℝ) ^ l / 2 ≤ a * (3 : ℝ) ^ L') (ha : a ≤ 14) :
    cube x l ⊆ cube z' (farScale d L') := by
  refine collar_cube_subset hx ?_
  have h3 : (0 : ℝ) < (3 : ℝ) ^ L' := zpow_pos three_pos _
  have hs : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast (one_le_two.trans hd))
  have hf := mul_le_mul_of_nonneg_right (collar_three_farOffset (d := d)) h3.le
  rw [farScale, zpow_add₀ (three_ne_zero' ℝ), mul_comm ((3 : ℝ) ^ L')]
  have h1 := mul_le_mul_of_nonneg_right ha h3.le
  have h2 := mul_le_mul_of_nonneg_right hs h3.le
  nlinarith only [hl, h1, h2, hf, h3]

private theorem collar_translateSet_eq_cube (z : Vec d) (L : ℤ) :
    translateSet z (openCubeSet (originCube d L)) = cube z L := by
  ext x
  rw [mem_translateSet_iff_sub_mem, cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    neg_add_eq_sub]

/-- The centre of a Whitney cube of `z' + □_{L'}` is near `z'`. -/
private theorem collar_norm_cubeCenter_sub [NeZero d] {z' : Vec d} {L' : ℤ} {Q : TriadicCube d}
    (hQ : Q ∈ whitneyCubes (cube z' L') L') :
    ‖cubeCenter Q - z'‖ ≤ (1 / 2 + 6 * Real.sqrt d) * (3 : ℝ) ^ L' := by
  have hc : cubeCenter Q ∈ cubeSet Q := openCubeSet_subset_cubeSet Q (by
    rw [← ball_cubeCenter_eq_openCubeSet]
    exact Metric.mem_ball_self (cubeRadius_pos Q))
  have h := patch_subset_grandchild_ball z' L'
  rw [collar_translateSet_eq_cube] at h
  have h' := h (cubeSet_subset_patch hQ hc)
  rw [Metric.mem_ball, dist_eq_norm] at h'
  exact h'.le

/-- Step 3, the cubes with `l_Q ≥ L' - 3`, and every Whitney cube: `81Q ⊆ z' + □_{L^♯}`. -/
theorem collar_whitney_subset_far [NeZero d] (hd : 2 ≤ d) {z' : Vec d} {L' : ℤ}
    {Q : TriadicCube d} (hQ : Q ∈ whitneyCubes (cube z' L') L') :
    cube (cubeCenter Q) (Q.scale + 4) ⊆ cube z' (farScale d L') := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ L' := zpow_pos three_pos _
  refine collar_subset_far hd (a := 27 / 2) ((collar_norm_cubeCenter_sub hQ).trans
    (mul_le_mul_of_nonneg_right (by linarith only) h3.le)) ?_ (by norm_num)
  have hs := whitney_scale_le hQ
  have h1 : (3 : ℝ) ^ (Q.scale + 4) ≤ (3 : ℝ) ^ (L' + 3) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [zpow_add₀ (three_ne_zero' ℝ) L'] at h1
  exact (div_le_div_of_nonneg_right h1 zero_le_two).trans_eq (by norm_num; ring)

private theorem collar_vecNorm_le (v : Vec d) : vecNorm v ≤ Real.sqrt d * ‖v‖ := by
  rw [← sq_le_sq₀ (Homogenization.Book.Ch02.vecNorm_nonneg v)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v)),
    Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  calc vecNormSq v = ∑ i, v i * v i := rfl
    _ ≤ ∑ _i : Fin d, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        have h := pow_le_pow_left₀ (abs_nonneg (v i)) (norm_le_pi_norm v i) 2
        rwa [sq_abs, sq] at h
    _ = (d : ℝ) * ‖v‖ ^ 2 := by simp

/-- Step 3, the points `z_ι ∈ z' + 3^{L'} ℤ^d`: for every Whitney cube there is one of them with
`x_Q ∈ H_{z_ι}`, with `B_ι = z_ι + □_{L'+1} ⊆ z' + □_{L^♯}`, and such that the points within
`(2/3) 3^{L'}` of `z_ι` lie in `N_{ρ_c}` of the window `(I, z', L')`. -/
theorem collar_exists_centre [NeZero d] (hd : 2 ≤ d) {z' : Vec d} {L' : ℤ}
    {Q : TriadicCube d} (hQ : Q ∈ whitneyCubes (cube z' L') L') :
    ∃ zi : Vec d, cubeCenter Q ∈ Metric.ball zi (14 / 27 * (3 : ℝ) ^ L') ∧
      cube zi (L' + 1) ⊆ cube z' (farScale d L') ∧
      ∀ V : Root.Window d, (V.rot : Mat d) = 1 → V.centre = z' → V.scale = L' →
        {x : Vec d | ‖x - zi‖ < 2 / 3 * (3 : ℝ) ^ L'} ⊆
          matVecMul (V.rot : Mat d) ⁻¹' V.nbhd (Root.rhoC d) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ L' := zpow_pos three_pos _
  have hs : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast (one_le_two.trans hd))
  set x := cubeCenter Q with hx
  set zi : Vec d := fun i ↦ z' i + (3 : ℝ) ^ L' * (round ((x i - z' i) / (3 : ℝ) ^ L') : ℝ)
    with hzi
  have hnear : ‖x - zi‖ ≤ (3 : ℝ) ^ L' / 2 := by
    refine (pi_norm_le_iff_of_nonneg (div_nonneg h3.le zero_le_two)).2 fun i ↦ ?_
    have h := abs_sub_round ((x i - z' i) / (3 : ℝ) ^ L')
    have e : x i - zi i = (3 : ℝ) ^ L' * ((x i - z' i) / (3 : ℝ) ^ L' -
        (round ((x i - z' i) / (3 : ℝ) ^ L') : ℝ)) := by
      rw [mul_sub, mul_div_cancel₀ _ h3.ne', hzi]
      ring
    rw [Pi.sub_apply, Real.norm_eq_abs, e, abs_mul, abs_of_pos h3]
    exact (mul_le_mul_of_nonneg_left h h3.le).trans_eq (by ring)
  have hzz : ‖zi - z'‖ ≤ (1 + 6 * Real.sqrt d) * (3 : ℝ) ^ L' := by
    refine (norm_sub_le_norm_sub_add_norm_sub zi x z').trans ?_
    rw [norm_sub_rev]
    refine (add_le_add hnear (collar_norm_cubeCenter_sub hQ)).trans_eq ?_
    ring
  refine ⟨zi, ?_, ?_, fun V hrot hc hscale w hw ↦ ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    exact hnear.trans_lt (by linarith only [h3])
  · refine collar_subset_far hd (a := 3 / 2) hzz (le_of_eq ?_) (by norm_num)
    rw [zpow_add_one₀ (three_ne_zero' ℝ)]
    ring
  · have hz' : z' ∈ V.carrier := by
      have h : z' ∈ cube z' L' := by
        rw [mem_cube_iff_norm_sub_lt, sub_self, norm_zero]
        exact div_pos h3 two_pos
      rw [Root.Window.carrier, hrot, hc, hscale, compare_rotCube_one]
      exact h
    rw [Set.mem_preimage, hrot]
    have hm : matVecMul (1 : Mat d) w = w := Matrix.one_mulVec w
    rw [hm]
    refine ⟨z', hz', ?_⟩
    rw [hscale]
    have hv : vecNorm (w - z') ≤ Real.sqrt d * ‖w - z'‖ := collar_vecNorm_le _
    have hn : ‖w - z'‖ < (2 / 3 + (1 + 6 * Real.sqrt d)) * (3 : ℝ) ^ L' := by
      refine (norm_sub_le_norm_sub_add_norm_sub w zi z').trans_lt ?_
      rw [add_mul]
      exact add_lt_add_of_lt_of_le hw hzz
    have hrho : 2 / 3 + (1 + 6 * Real.sqrt d) ≤ Root.rhoC d := by
      have h0 : (0 : ℝ) < 2 + 8 * Real.sqrt d := by positivity
      have h1 : 2 + 8 * Real.sqrt d ≤ (3 : ℝ) ^ Root.cG d := by
        rw [← Real.rpow_natCast]
        exact (Real.logb_le_iff_le_rpow (by norm_num) h0).1 (Nat.le_ceil _)
      rw [Root.rhoC, Root.rho2]
      linarith only [h1, hs]
    have hfin : ‖w - z'‖ < Root.rhoC d * (3 : ℝ) ^ L' :=
      hn.trans_le (mul_le_mul_of_nonneg_right hrho h3.le)
    refine hv.trans_lt ((mul_lt_mul_of_pos_left hfin (zero_lt_one.trans_le hs)).trans_eq ?_)
    ring

/-- The root `v = z' + 3^{L'-h-2} y` of the configuration, for `y ∈ □_h`, and its window. -/
theorem collar_root_facts {n L' : ℤ} {h : ℕ} (hn : n + 2 + h ≤ L') (z' y : Fin d → ℤ)
    (hy : y ∈ cellIndex d 0 h) :
    (fun k ↦ z' k + 3 ^ (L' - h - 2 - n).toNat * y k) - z' ∈
        subcubeIndex d n (L' - h - 2) (L' - 2) ∧
      latticePt n (fun k ↦ z' k + 3 ^ (L' - h - 2 - n).toNat * y k) =
        latticePt n z' + (3 : ℝ) ^ (L' - h - 2) • (fun k ↦ (y k : ℝ)) ∧
      latticePt n z' + (3 : ℝ) ^ (L' - h - 2) • (fun k ↦ (y k : ℝ)) ∈
        cube (latticePt n z') (L' - 2) := by
  have h3 : (3 : ℝ) ^ n * (3 : ℝ) ^ (L' - h - 2 - n).toNat = (3 : ℝ) ^ (L' - h - 2) := by
    rw [← zpow_natCast, ← zpow_add₀ (three_ne_zero' ℝ), Int.toNat_of_nonneg (by omega)]
    congr 1
    ring
  have hy' : ∀ k, |(y k : ℝ)| < (3 : ℝ) ^ (h : ℤ) / 2 := by
    have h1 : ((3 : ℝ) ^ (0 : ℤ) • fun k ↦ (y k : ℝ)) ∈ openCubeSet (originCube d h) := hy
    rw [zpow_zero, one_smul, mem_openCubeSet_originCube_iff] at h1
    exact fun k ↦ abs_lt.2 ⟨by linarith only [(h1 k).1], by linarith only [(h1 k).2]⟩
  have hmem : ((3 : ℝ) ^ (L' - h - 2) • fun k ↦ (y k : ℝ)) ∈
      openCubeSet (originCube d (L' - 2)) := by
    rw [mem_openCubeSet_originCube_iff]
    intro k
    have hpos : (0 : ℝ) < (3 : ℝ) ^ (L' - h - 2) := zpow_pos three_pos _
    have he : (3 : ℝ) ^ (L' - 2) = (3 : ℝ) ^ (L' - h - 2) * (3 : ℝ) ^ (h : ℤ) := by
      rw [← zpow_add₀ (three_ne_zero' ℝ)]
      congr 1
      ring
    have hk := mul_lt_mul_of_pos_left (hy' k) hpos
    have habs : |((3 : ℝ) ^ (L' - h - 2) • fun k ↦ (y k : ℝ)) k| < (3 : ℝ) ^ (L' - 2) / 2 := by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hpos]
      exact hk.trans_eq (by rw [he]; ring)
    exact ⟨by linarith only [(abs_lt.1 habs).1], by linarith only [(abs_lt.1 habs).2]⟩
  have hsub : (fun k ↦ z' k + 3 ^ (L' - h - 2 - n).toNat * y k) - z' =
      fun k ↦ 3 ^ (L' - h - 2 - n).toNat * y k := by
    funext k
    simp
  have hlat : latticePt n (fun k ↦ 3 ^ (L' - h - 2 - n).toNat * y k) =
      (3 : ℝ) ^ (L' - h - 2) • fun k ↦ (y k : ℝ) := by
    funext k
    simp only [latticePt, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [← mul_assoc, h3]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsub]
    refine ⟨fun k ↦ dvd_mul_right _ _, ?_⟩
    change latticePt n (fun k ↦ 3 ^ (L' - h - 2 - n).toNat * y k) ∈
      openCubeSet (originCube d (L' - 2))
    rw [hlat]
    exact hmem
  · rw [← hlat]
    funext k
    simp only [latticePt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  · rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_cancel_left]
    exact hmem

end AnomalousScaling.LocalStability
