module

public import AnomalousScaling.Prelim.Defs.Paths

/-!
# The geometry of the paths with marked scales

AZ, proof of Lemma `l.pre.count`, Step 1 (`sections/05-preliminaries.tex:239`), also used in the
proof of Lemma `l.pre.regularity` (`05:355`). Here `U_l(x) = cube (pathCentre T l x) l`, and
`‖·‖` on `Vec d` is the norm `|·|_∞`. The bound `⅙ 3^l = ½ 3^{l-1}` for the centre of `U_l(x)` is
`abs_pathCentre_sub_le`. The cubes `R U_l(x)` are the images of `U_l(x)`, so the inclusions below
hold for them too.
-/

public section

open Homogenization
open scoped Pointwise

namespace AnomalousScaling

variable {d : ℕ}

/-- `x + □_l` is the ball of radius `3^l/2` about `x` for the norm `|·|_∞`. -/
theorem mem_cube_iff_norm_sub_lt {c y : Vec d} {l : ℤ} :
    y ∈ cube c l ↔ ‖y - c‖ < (3 : ℝ) ^ l / 2 := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ l / 2 := div_pos (zpow_pos three_pos _) two_pos
  rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub,
    mem_openCubeSet_originCube_iff, pi_norm_lt_iff h3]
  refine forall_congr' fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_lt, neg_mul, one_div_mul_eq_div]

private theorem norm_pathCentre_sub_le' (T : Finset ℤ) (l : ℤ) (x : Vec d) :
    ‖pathCentre T l x - x‖ ≤ (3 : ℝ) ^ (l - 1) / 2 :=
  (pi_norm_le_iff_of_nonneg (div_nonneg (zpow_nonneg (by norm_num) _) two_pos.le)).2 fun i ↦
    abs_pathCentre_sub_le T l x i

private theorem three_zpow_eq_mul_sub_one (l : ℤ) : (3 : ℝ) ^ l = 3 * (3 : ℝ) ^ (l - 1) := by
  rw [mul_comm, ← zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), sub_add_cancel]

/-- **Step 1**: the points of `U_l(x)` lie within `⅔ 3^l` of `x`. -/
theorem norm_sub_lt_of_mem_pathCube {T : Finset ℤ} {l : ℤ} {x y : Vec d}
    (hy : y ∈ cube (pathCentre T l x) l) : ‖y - x‖ < 2 / 3 * (3 : ℝ) ^ l := by
  have h := (norm_sub_le_norm_sub_add_norm_sub y (pathCentre T l x) x).trans_lt
    (add_lt_add_of_lt_of_le (mem_cube_iff_norm_sub_lt.1 hy) (norm_pathCentre_sub_le' T l x))
  refine h.trans_eq ?_
  rw [three_zpow_eq_mul_sub_one l]
  ring

/-- **`05:355`**: the cubes of a path are nested, `U_{l'}(x) ⊆ U_l(x)` for `l' ≤ l`. -/
theorem pathCube_mono (T : Finset ℤ) (x : Vec d) {l' l : ℤ} (h : l' ≤ l) :
    cube (pathCentre T l' x) l' ⊆ cube (pathCentre T l x) l := by
  rcases h.eq_or_lt with rfl | h
  · exact subset_rfl
  intro y hy
  rw [mem_cube_iff_norm_sub_lt] at hy ⊢
  have h1 : (3 : ℝ) ^ l' ≤ (3 : ℝ) ^ (l - 1) := zpow_le_zpow_right₀ (by norm_num) (by lia)
  have h2 : (3 : ℝ) ^ (l' - 1) ≤ (3 : ℝ) ^ (l - 1) := zpow_le_zpow_right₀ (by norm_num) (by lia)
  have h3 : (3 : ℝ) ^ (l' - 1) * 3 = (3 : ℝ) ^ l' := by
    rw [mul_comm, ← three_zpow_eq_mul_sub_one]
  have h4 := norm_pathCentre_sub_le' T l' x
  have h5 := norm_pathCentre_sub_le' T l x
  rw [norm_sub_rev] at h5
  have h6 := norm_sub_le_norm_sub_add_norm_sub y (pathCentre T l' x) (pathCentre T l x)
  have h7 := norm_sub_le_norm_sub_add_norm_sub (pathCentre T l' x) x (pathCentre T l x)
  have h8 : (0 : ℝ) < (3 : ℝ) ^ (l - 1) := zpow_pos three_pos _
  rw [three_zpow_eq_mul_sub_one l]
  linarith only [hy, h1, h2, h3, h4, h5, h6, h7, h8]

/-- **`05:355`**: if `|x - z|_∞ < ⅔ 3^{l₁}` and `j ≤ l₁`, then `U_j(x) ⊆ z + □_{l₁+1}`. -/
theorem pathCube_subset_cube_succ (T : Finset ℤ) {x z : Vec d} {j l₁ : ℤ}
    (hx : ‖x - z‖ < 2 / 3 * (3 : ℝ) ^ l₁) (hj : j ≤ l₁) :
    cube (pathCentre T j x) j ⊆ cube z (l₁ + 1) := by
  refine (pathCube_mono T x hj).trans fun y hy ↦ mem_cube_iff_norm_sub_lt.2 ?_
  have h := (norm_sub_le_norm_sub_add_norm_sub y x z).trans_lt
    (add_lt_add (norm_sub_lt_of_mem_pathCube hy) hx)
  rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
  have h8 : (0 : ℝ) < (3 : ℝ) ^ l₁ := zpow_pos three_pos _
  linarith only [h, h8]

/-- **Step 1**: for `l' ≤ l`, either `x_l ∈ 3^{l'} ℤ^d` or `x_l = x_{l'}`. So the cubes of
`𝒬_{l'}(U_l(x))` are centred in `(x_{l'} + 3^{l'} ℤ^d) ∪ 3^{l'} ℤ^d`, a set independent of `l`. -/
theorem pathCentre_mem_lattice_or_eq (T : Finset ℤ) (x : Vec d) {l' l : ℤ} (h : l' ≤ l) :
    (∃ n : Fin d → ℤ, pathCentre T l x = (3 : ℝ) ^ l' • fun i ↦ (n i : ℝ)) ∨
      pathCentre T l x = pathCentre T l' x := by
  by_cases hne : (T.filter fun t ↦ t + 2 ≤ l).Nonempty
  swap
  · have hne' : ¬(T.filter fun t ↦ t + 2 ≤ l').Nonempty := fun ⟨t, ht⟩ ↦ by
      rw [Finset.mem_filter] at ht
      exact hne ⟨t, Finset.mem_filter.2 ⟨ht.1, ht.2.trans h⟩⟩
    right
    rw [pathCentre, pathCentre, dite_eq_right hne, dite_eq_right hne']
  set t := (T.filter fun t ↦ t + 2 ≤ l).max' hne with ht
  have htT := Finset.mem_filter.1 ((T.filter fun t ↦ t + 2 ≤ l).max'_mem hne)
  rw [← ht] at htT
  rcases le_or_gt l' (t + 1) with hl | hl
  · left
    obtain ⟨k, hk⟩ := Int.le.dest hl
    refine ⟨fun i ↦ 3 ^ k * ⌊x i / (3 : ℝ) ^ (t + 1) + 1 / 2⌋, ?_⟩
    rw [pathCentre, dite_eq_left hne]
    funext i
    rw [← ht, Pi.smul_apply, smul_eq_mul, ← hk, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
      zpow_natCast]
    push_cast
    ring
  · right
    have hmem : t ∈ T.filter fun t ↦ t + 2 ≤ l' := Finset.mem_filter.2 ⟨htT.1, by lia⟩
    have hne' : (T.filter fun t ↦ t + 2 ≤ l').Nonempty := ⟨t, hmem⟩
    have heq : (T.filter fun t ↦ t + 2 ≤ l').max' hne' = t := by
      refine le_antisymm (Finset.max'_le _ _ _ fun u hu ↦ ?_) (Finset.le_max' _ _ hmem)
      have hu' := Finset.mem_filter.1 hu
      have hul : u ∈ T.filter fun t ↦ t + 2 ≤ l :=
        Finset.mem_filter.2 ⟨hu'.1, le_trans hu'.2 h⟩
      exact Finset.le_max' (T.filter fun t ↦ t + 2 ≤ l) u hul
    rw [pathCentre, pathCentre, dite_eq_left hne, dite_eq_left hne', heq]

end AnomalousScaling
