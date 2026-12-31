module

public import AnomalousScaling.Root.Defs.Windows
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.triadicSubcubes
public import Homogenization.CoarseGraining.Definitions

/-!
# Windows, cell moments and the tree of windows

AZ `sections/08-weighted.tex:10-15` (Definition d.wt.window: windows, inner cube, cell moment),
`:102-121` (Definition d.wt.tree: children, tree, bottom windows, cutoffs, inside σ-algebra, and
(e.wt.tiling)). A window of §8 is a window `AnomalousScaling.Root.Window` of §7 of scale `l ≥ n + 2`; its cube
`W_V` is `V.carrier` and `Ω_w = w.nbhd (rhoC d + 3)`. The children of `w` are the windows
`childWindow h w z`, `z ∈ cellIndex d 0 h`, that is `|z|_∞ ≤ (3^h - 1)/2`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3
open scoped Pointwise

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

/-- The cell moment `𝒞_V(G) = ⨍_{y ∈ 3^nℤ^d ∩ □_{l-2}} |Re' · (G)_{R(x+y+□_n)}|^p`. -/
@[expose] noncomputable def windowCellMoment (n : ℤ) (e' : Vec d) (p : ℝ) (V : Window d)
    (G : Vec d → Vec d) : ℝ :=
  (∑ᶠ z ∈ cellIndex d n (V.scale - 2),
      |vecDot (matVecMul (V.rot : Mat d) e')
        (volumeAverageVec (rotCube (V.rot : Mat d)
          (V.centre + (3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n) G)| ^ p) /
    (cellIndex d n (V.scale - 2)).ncard

theorem windowCellMoment_nonneg (n : ℤ) (e' : Vec d) (p : ℝ) (V : Window d)
    (G : Vec d → Vec d) : 0 ≤ windowCellMoment n e' p V G :=
  div_nonneg (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (Nat.cast_nonneg _)

/-- The window `(I, 0, l)`. -/
@[expose] def baseWindow (d : ℕ) (l : ℤ) : Window d :=
  ⟨1, 0, l, 0, funext fun i ↦ by simp⟩

/-- The child `(R, x + 3^{l-h-2} z, l - h)` of the window `w = (R, x, l)`. -/
@[expose] noncomputable def childWindow (h : ℕ) (w : Window d) (z : Fin d → ℤ) : Window d where
  rot := w.rot
  centre := w.centre + (3 : ℝ) ^ (w.scale - h - 2) • fun i ↦ (z i : ℝ)
  scale := w.scale - h
  centre_mem := by
    obtain ⟨z₀, h₀⟩ := w.centre_mem
    refine ⟨fun i ↦ 3 ^ h * z₀ i + z i, funext fun i ↦ ?_⟩
    have h3 : (3 : ℝ) ^ (w.scale - 2) = (3 : ℝ) ^ (w.scale - h - 2) * 3 ^ h := by
      rw [← zpow_natCast (3 : ℝ) h, ← zpow_add₀ three_ne_zero]
      congr 1
      ring
    simp only [h₀, h3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring

/-! ### Containments -/

private theorem wtCube_subset {x y : Vec d} {k l : ℤ}
    (h : ∀ i, |y i - x i| + (3 : ℝ) ^ k / 2 ≤ (3 : ℝ) ^ l / 2) : cube y k ⊆ cube x l := by
  intro u hu
  rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff] at hu ⊢
  intro i
  have h1 := hu i
  simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply] at h1 ⊢
  have h2 := abs_le.1 (le_sub_iff_add_le.2 (h i))
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

/-- `cellIndex d n (n + N)` is the set of `z` with `|z_i| ≤ (3^N - 1)/2`. -/
private theorem wtMem_cellIndex {n k : ℤ} {N : ℕ} (hk : k = n + N) (z : Fin d → ℤ) :
    z ∈ cellIndex d n k ↔ ∀ i, -(3 : ℤ) ^ N < 2 * z i ∧ 2 * z i < (3 : ℤ) ^ N := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos three_pos _
  have hl : (3 : ℝ) ^ k = (3 : ℝ) ^ n * (3 : ℝ) ^ N := by
    rw [hk, zpow_add₀ (three_ne_zero' ℝ), zpow_natCast]
  simp only [cellIndex, Set.mem_ofPred_eq, mem_openCubeSet_originCube_iff, Pi.smul_apply,
    smul_eq_mul]
  refine forall_congr' fun i ↦ and_congr ?_ ?_
  · rw [← Int.cast_lt (R := ℝ), hl,
      show -(1 / 2) * ((3 : ℝ) ^ n * 3 ^ N) = (3 : ℝ) ^ n * (-(3 ^ N) / 2) by ring,
      mul_lt_mul_iff_right₀ h3]
    push_cast
    constructor <;> intro h <;> linarith only [h]
  · rw [← Int.cast_lt (R := ℝ), hl,
      show 1 / 2 * ((3 : ℝ) ^ n * 3 ^ N) = (3 : ℝ) ^ n * (3 ^ N / 2) by ring,
      mul_lt_mul_iff_right₀ h3]
    push_cast
    constructor <;> intro h <;> linarith only [h]

/-- The coordinates of `3^m z`, for `z` in `cellIndex d m (m + N)`. -/
private theorem wtAbs_lattice_le {m k : ℤ} {N : ℕ} (hk : k = m + N) {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d m k) (i : Fin d) :
    |(3 : ℝ) ^ m * (z i : ℝ)| ≤ ((3 : ℝ) ^ k - (3 : ℝ) ^ m) / 2 := by
  have h := (wtMem_cellIndex hk z).1 hz i
  have h1 : 2 * |z i| ≤ (3 : ℤ) ^ N - 1 := by
    have := abs_lt.2 (show -(3 : ℤ) ^ N < 2 * z i ∧ 2 * z i < 3 ^ N from h)
    rw [abs_mul, abs_two] at this
    lia
  have h2 : 2 * |(z i : ℝ)| ≤ (3 : ℝ) ^ N - 1 := by exact_mod_cast h1
  have h3 : (0 : ℝ) < (3 : ℝ) ^ m := zpow_pos three_pos _
  have h4 := mul_le_mul_of_nonneg_left h2 h3.le
  rw [hk, zpow_add₀ (three_ne_zero' ℝ), zpow_natCast, abs_mul, abs_of_pos h3]
  linarith only [h4]

/-- `cellIndex d n k` is finite for `n ≤ k`. -/
theorem finite_cellIndex_window {n k : ℤ} (hk : n ≤ k) : (cellIndex d n k).Finite := by
  obtain ⟨N, rfl⟩ := Int.le.dest hk
  refine (Set.Finite.pi fun _ : Fin d ↦ Set.finite_Icc (-(3 : ℤ) ^ N) (3 ^ N)).subset
    fun z hz i _ ↦ ?_
  have := (wtMem_cellIndex rfl z).1 hz i
  exact ⟨by lia, by lia⟩

/-- The cubes of `𝒬_k(Q)` lie in `Q`. -/
theorem subset_of_mem_triadicSubcubes {R : Mat d} {x : Vec d} {k l : ℤ} (hk : k ≤ l)
    {Q : Set (Vec d)} (hQ : Q ∈ triadicSubcubes R x l k) : Q ⊆ rotCube R x l := by
  obtain ⟨z, hz, rfl⟩ := hQ
  refine Set.image_mono (wtCube_subset fun i ↦ ?_)
  obtain ⟨N, hN⟩ := Int.le.dest hk
  have h := wtAbs_lattice_le hN.symm hz i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
  linarith only [h]

/-- A cell `R(x + y + □_n)`, `y ∈ 3^nℤ^d ∩ □_{l-2}`, lies in `W_V`. -/
theorem cell_subset_carrier {n : ℤ} {V : Window d} (hn : n + 2 ≤ V.scale) {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d n (V.scale - 2)) :
    rotCube (V.rot : Mat d) (V.centre + (3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n ⊆ V.carrier := by
  refine Set.image_mono (wtCube_subset fun i ↦ ?_)
  obtain ⟨N, hN⟩ := Int.le.dest (show n ≤ V.scale - 2 by lia)
  have h1 := wtAbs_lattice_le hN.symm hz i
  have h2 : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ (V.scale - 2) := zpow_le_zpow_right₀ (by norm_num) (by lia)
  have h3 : (3 : ℝ) ^ (V.scale - 2) ≤ (3 : ℝ) ^ V.scale :=
    zpow_le_zpow_right₀ (by norm_num) (by lia)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
  linarith only [h1, h2, h3]

/-- The cube of scale `i` at the centre of a child `v` of `w` lies in `W_w`, if `i < l`, or
`i = l - h`. -/
theorem rotCube_child_subset {h : ℕ} {w : Window d} {z : Fin d → ℤ} (hz : z ∈ cellIndex d 0 h)
    {i : ℤ} (hi : i ≤ w.scale - 1 ∨ i = w.scale - h) :
    rotCube (w.rot : Mat d) (childWindow h w z).centre i ⊆ w.carrier := by
  refine Set.image_mono (wtCube_subset fun k ↦ ?_)
  have hz1 := wtAbs_lattice_le (show (h : ℤ) = 0 + h by simp) hz k
  rw [zpow_natCast, zpow_zero, one_mul] at hz1
  have hs : (0 : ℝ) < (3 : ℝ) ^ (w.scale - h - 2) := zpow_pos three_pos _
  have e1 : (3 : ℝ) ^ (w.scale - h - 2) * 3 ^ h = (3 : ℝ) ^ (w.scale - 2) := by
    rw [← zpow_natCast (3 : ℝ) h, ← zpow_add₀ three_ne_zero]
    congr 1
    ring
  have e2 : (3 : ℝ) ^ (w.scale - 2) = (3 : ℝ) ^ (w.scale - 1) / 3 := by
    rw [show w.scale - 1 = w.scale - 2 + 1 by ring, zpow_add_one₀ three_ne_zero]
    ring
  have e3 : (3 : ℝ) ^ (w.scale - 1) = (3 : ℝ) ^ w.scale / 3 := by
    rw [zpow_sub_one₀ three_ne_zero, div_eq_mul_inv]
  have hzk : |(childWindow h w z).centre k - w.centre k| ≤
      (3 : ℝ) ^ (w.scale - 2) / 2 - (3 : ℝ) ^ (w.scale - h - 2) / 2 := by
    simp only [childWindow, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left,
      abs_mul, abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left hz1 hs.le).trans_eq (by rw [← e1]; ring)
  have h0 : (0 : ℝ) < (3 : ℝ) ^ w.scale := zpow_pos three_pos _
  rcases hi with hi | hi
  · have h3 : (3 : ℝ) ^ i ≤ (3 : ℝ) ^ (w.scale - 1) := zpow_le_zpow_right₀ (by norm_num) hi
    linarith only [hzk, h3, hs, e2, e3, h0]
  · have h3 : (3 : ℝ) ^ i ≤ (3 : ℝ) ^ w.scale := zpow_le_zpow_right₀ (by norm_num) (by lia)
    have h4 : (3 : ℝ) ^ (w.scale - h - 2) = (3 : ℝ) ^ i / 9 := by
      rw [hi, zpow_sub₀ (three_ne_zero' ℝ) (w.scale - h) 2]
      norm_num
    linarith only [hzk, h3, h4, e2, e3, h0]

/-- `W_v ⊆ W_w` for a child `v` of `w`. -/
theorem carrier_childWindow_subset {h : ℕ} {w : Window d} {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d 0 h) : (childWindow h w z).carrier ⊆ w.carrier :=
  rotCube_child_subset hz (.inr rfl)

/-- The closure of `W_w` lies in `N_1(w)`. -/
theorem closure_carrier_subset_nbhd_one [NeZero d] (w : Window d) :
    closure w.carrier ⊆ w.nbhd 1 := by
  have hs : 0 < Real.sqrt d * (3 : ℝ) ^ w.scale :=
    mul_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_neZero d))) (zpow_pos three_pos _)
  refine (closure_mono fun x hx ↦ (?_ : x ∈ w.nbhd (1 / 2))).trans
    (w.closure_nbhd_subset (by norm_num))
  refine ⟨x, hx, ?_⟩
  rw [sub_self, show vecNorm (0 : Vec d) = 0 by simp [vecNorm], mul_assoc]
  exact mul_pos one_half_pos hs

/-! ### The tiling (e.wt.tiling) -/

/-- **(e.wt.tiling)** (`08:118-121`): `𝒞_w(G) = ⨍_v 𝒞_v(G)`, the average over the children `v`
of `w`, if `l - h ≥ n + 2`. The two sides average the same cells, so no integrability of `G`
is needed. -/
theorem windowCellMoment_eq_average_children {n : ℤ} {h : ℕ} {w : Window d}
    (hn : n + 2 ≤ w.scale - h) (e' : Vec d) (p : ℝ) (G : Vec d → Vec d) :
    windowCellMoment n e' p w G =
      (∑ᶠ z ∈ cellIndex d 0 h, windowCellMoment n e' p (childWindow h w z) G) /
        (cellIndex d 0 h).ncard := by
  obtain ⟨N, hN⟩ := Int.le.dest (show n ≤ w.scale - h - 2 by lia)
  set A : ℤ := 3 ^ N with hA
  set B : ℤ := 3 ^ h with hB
  have hbig : ∀ k, k ∈ cellIndex d n (w.scale - 2) ↔
      ∀ i, -(A * B) < 2 * k i ∧ 2 * k i < A * B := fun k ↦ by
    rw [hA, hB, ← pow_add]
    exact wtMem_cellIndex (by push_cast; lia) k
  have hsmall : ∀ k, k ∈ cellIndex d n (w.scale - h - 2) ↔ ∀ i, -A < 2 * k i ∧ 2 * k i < A :=
    fun k ↦ wtMem_cellIndex hN.symm k
  have hchild : ∀ z, z ∈ cellIndex d 0 h ↔ ∀ i, -B < 2 * z i ∧ 2 * z i < B :=
    fun z ↦ wtMem_cellIndex (by simp) z
  have hAo : A % 2 = 1 := Int.odd_iff.1 (Odd.pow (by decide))
  have hBo : B % 2 = 1 := Int.odd_iff.1 (Odd.pow (by decide))
  have hA0 : 0 < A := pow_pos (by norm_num) _
  have fbig := finite_cellIndex_window (d := d) (show n ≤ w.scale - 2 by lia)
  have fsmall := finite_cellIndex_window (d := d) (show n ≤ w.scale - h - 2 by lia)
  have fchild := finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by lia)
  let φ : (Fin d → ℤ) × (Fin d → ℤ) → Fin d → ℤ := fun q i ↦ A * q.1 i + q.2 i
  have hbij : Set.BijOn φ (cellIndex d 0 h ×ˢ cellIndex d n (w.scale - h - 2))
      (cellIndex d n (w.scale - 2)) := by
    refine ⟨fun q hq ↦ (hbig _).2 fun i ↦ ?_, fun q hq r hr hqr ↦ ?_, fun k hk ↦ ?_⟩
    · have h1 := (hchild _).1 hq.1 i
      have h2 := (hsmall _).1 hq.2 i
      have h3 := mul_le_mul_of_nonneg_left (show 2 * q.1 i ≤ B - 1 by lia) hA0.le
      have h4 := mul_le_mul_of_nonneg_left (show -(B - 1) ≤ 2 * q.1 i by lia) hA0.le
      change -(A * B) < 2 * (A * q.1 i + q.2 i) ∧ 2 * (A * q.1 i + q.2 i) < A * B
      constructor <;> linarith only [h2.1, h2.2, h3, h4]
    · have key : ∀ i, q.1 i = r.1 i ∧ q.2 i = r.2 i := fun i ↦ by
        have h1 := (hsmall _).1 hq.2 i
        have h2 := (hsmall _).1 hr.2 i
        have h3 : A * q.1 i + q.2 i = A * r.1 i + r.2 i := congrFun hqr i
        have h4 : A * (q.1 i - r.1 i) = r.2 i - q.2 i := by linear_combination h3
        have h5 : r.2 i - q.2 i = 0 :=
          Int.eq_zero_of_abs_lt_dvd ⟨_, h4.symm⟩ (abs_lt.2 ⟨by lia, by lia⟩)
        rw [h5, mul_eq_zero] at h4
        exact ⟨by lia, by lia⟩
      exact Prod.ext (funext fun i ↦ (key i).1) (funext fun i ↦ (key i).2)
    · refine ⟨(fun i ↦ (k i + A / 2) / A, fun i ↦ (k i + A / 2) % A - A / 2),
        ⟨(hchild _).2 fun i ↦ ?_, (hsmall _).2 fun i ↦ ?_⟩, funext fun i ↦ ?_⟩
      · have hk' := (hbig k).1 hk i
        have e := Int.mul_ediv_add_emod (k i + A / 2) A
        have m1 := Int.emod_nonneg (k i + A / 2) hA0.ne'
        have m2 := Int.emod_lt_of_pos (k i + A / 2) hA0
        have h1 : A * (2 * ((k i + A / 2) / A)) < A * (B + 1) := by
          linarith only [e, m1, hk'.2, show 2 * (A / 2) ≤ A by lia]
        have h2 : A * (-(B + 1)) < A * (2 * ((k i + A / 2) / A)) := by
          linarith only [e, hk'.1, show 2 * ((k i + A / 2) % A) ≤ 2 * (A - 1) by lia,
            show A - 1 ≤ 2 * (A / 2) by lia]
        have h3 := lt_of_mul_lt_mul_left h1 hA0.le
        have h4 := lt_of_mul_lt_mul_left h2 hA0.le
        exact ⟨by lia, by lia⟩
      · have m1 := Int.emod_nonneg (k i + A / 2) hA0.ne'
        have m2 := Int.emod_lt_of_pos (k i + A / 2) hA0
        exact ⟨by lia, by lia⟩
      · change A * ((k i + A / 2) / A) + ((k i + A / 2) % A - A / 2) = k i
        have e := Int.mul_ediv_add_emod (k i + A / 2) A
        lia
  -- the sum over the cells of `I_w` is the double sum over the children and their cells
  let f : (Fin d → ℤ) → ℝ := fun k ↦ |vecDot (matVecMul (w.rot : Mat d) e')
    (volumeAverageVec (rotCube (w.rot : Mat d)
      (w.centre + (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) n) G)| ^ p
  have hcell : ∀ z, windowCellMoment n e' p (childWindow h w z) G =
      (∑ k ∈ fsmall.toFinset, f (φ (z, k))) / (cellIndex d n (w.scale - h - 2)).ncard := by
    intro z
    have hc : ∀ k : Fin d → ℤ,
        (childWindow h w z).centre + (3 : ℝ) ^ n • (fun i ↦ (k i : ℝ)) =
          w.centre + (3 : ℝ) ^ n • fun i ↦ (φ (z, k) i : ℝ) := fun k ↦ by
      have e : (3 : ℝ) ^ (w.scale - h - 2) = (3 : ℝ) ^ n * (A : ℝ) := by
        rw [← hN, zpow_add₀ three_ne_zero, zpow_natCast, hA]
        norm_num
      funext i
      simp only [childWindow, φ, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    simp only [windowCellMoment, hc]
    rw [finsum_mem_eq_finite_toFinset_sum _ (show
      (cellIndex d n ((childWindow h w z).scale - 2)).Finite from fsmall)]
    rfl
  have hsum : ∑ᶠ k ∈ cellIndex d n (w.scale - 2), f k =
      ∑ z ∈ fchild.toFinset, ∑ k ∈ fsmall.toFinset, f (φ (z, k)) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ fbig,
      ← Finset.sum_product' (f := fun z k ↦ f (φ (z, k)))]
    refine (Finset.sum_nbij φ (fun q hq ↦ ?_) (fun q hq r hr ↦ ?_) (fun k hk ↦ ?_)
      fun _ _ ↦ rfl).symm
    · rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hq
      exact fbig.mem_toFinset.2 (hbij.mapsTo hq)
    · simp only [Finset.coe_product, Set.Finite.coe_toFinset] at hq hr
      exact hbij.injOn hq hr
    · rw [Set.Finite.coe_toFinset] at hk
      obtain ⟨q, hq, rfl⟩ := hbij.surjOn hk
      exact ⟨q, by simpa only [Finset.coe_product, Set.Finite.coe_toFinset] using hq, rfl⟩
  have hcard : (cellIndex d n (w.scale - 2)).ncard =
      (cellIndex d 0 h).ncard * (cellIndex d n (w.scale - h - 2)).ncard := by
    rw [← hbij.image_eq, hbij.injOn.ncard_image, Set.ncard_prod]
  change (∑ᶠ k ∈ cellIndex d n (w.scale - 2), f k) / _ = _
  rw [hsum, hcard, finsum_mem_eq_finite_toFinset_sum _ fchild]
  simp only [hcell, ← Finset.sum_div]
  rw [div_div, Nat.cast_mul, mul_comm]

/-! ### The tree -/

/-- The windows of the tree of `V` (Definition d.wt.tree(a)): `V` and, recursively, the children
of its windows of scales `m_a`, `a ≥ 2`, of the residue `r`. -/
inductive IsTreeWindow (n : ℤ) (h r : ℕ) (V : Window d) : Window d → Prop
  | root : IsTreeWindow n h r V V
  | child {w : Window d} {a : ℤ} {z : Fin d → ℤ} (hw : IsTreeWindow n h r V w) (ha : 2 ≤ a)
      (hs : w.scale = residueScale n h r a) (hz : z ∈ cellIndex d 0 h) :
      IsTreeWindow n h r V (childWindow h w z)

/-- The scale of the bottom windows of the tree of a window of scale `m_b`: `m_1` if `b ≥ 1`
and `m_0` if `b = 0`. -/
@[expose] def bottomScale (n : ℤ) (h r b : ℕ) : ℤ := residueScale n h r (min b 1 : ℕ)

/-- A set of marked scales adapted to a window of scale `m_b` (`08:22`): it contains
`m_1, …, m_b`, and `m_0` if `b = 0`. -/
@[expose] def IsAdapted (n : ℤ) (h r b : ℕ) (T : Finset ℤ) : Prop :=
  (∀ a : ℕ, 1 ≤ a → a ≤ b → residueScale n h r a ∈ T) ∧ (b = 0 → residueScale n h r 0 ∈ T)

open Classical in
/-- The cutoff `c_w` of a window of the tree: `c_V` at the root and `l_w + h` elsewhere. -/
@[expose] noncomputable def treeCutoff (h : ℕ) (V : Window d) (cV : ℤ) (w : Window d) : ℤ :=
  if w = V then cV else w.scale + h

/-- The inside σ-algebra `ℐ_w`: the completed σ-algebra of the shells of scale at most `l_w`
restricted to `N_1(w)`. -/
@[expose, instance_reducible] noncomputable def insideSigma (M : ABKModel d) (w : Window d) :
    MeasurableSpace (ℤ → Algsuperdiff.Frozen.Assumptions.ShellField d) :=
  sigmaLE M w.scale (w.nbhd 1)

/-- The windows of the tree of `V`, of scale `m_b`, have the levels `m_b, m_{b-1}, …` down to
the bottom, and their cubes lie in `W_V`. -/
theorem IsTreeWindow.exists_scale {n : ℤ} {h r b : ℕ} {V w : Window d}
    (hw : IsTreeWindow n h r V w) (hV : V.scale = residueScale n h r b) :
    (∃ a : ℕ, min b 1 ≤ a ∧ a ≤ b ∧ w.scale = residueScale n h r a) ∧ w.carrier ⊆ V.carrier := by
  induction hw with
  | root => exact ⟨⟨b, min_le_left _ _, le_rfl, hV⟩, subset_rfl⟩
  | @child w a z hw ha hs hz ih =>
      obtain ⟨⟨a', h1, h2, h3⟩, hsub⟩ := ih
      refine ⟨?_, (carrier_childWindow_subset hz).trans hsub⟩
      rcases Nat.eq_zero_or_pos h with h0 | h0
      · refine ⟨a', h1, h2, ?_⟩
        change w.scale - (h : ℤ) = _
        rw [h3, h0, Nat.cast_zero, sub_zero]
      · have haa : a = (a' : ℤ) := by
          have e : a * (h : ℤ) = (a' : ℤ) * h := by
            have := hs.symm.trans h3
            unfold residueScale at this
            lia
          exact mul_right_cancel₀ (by exact_mod_cast h0.ne') e
        refine ⟨a' - 1, by lia, by lia, ?_⟩
        change w.scale - (h : ℤ) = _
        rw [h3]
        unfold residueScale
        rw [Nat.cast_sub (show 1 ≤ a' by lia)]
        push_cast
        ring

end AnomalousScaling.Weighted
