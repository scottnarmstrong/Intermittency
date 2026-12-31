module

public import MatrixChaos.Frozen.Defs.cubeCells
public import MatrixChaos.Spectra.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! # Triadic subdivision and triple neighbors

A child has coordinate index `3 k + j` with `0 ≤ j < 3`. The open triple
of a cell contains the open ball of radius one side about every point of the cell.
At the same depth only its triple neighbors can meet such a ball.
-/

public section

open Set Metric
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra.Addresses

/-- Coordinate indices of the cells of a fixed depth inside a root cube. -/
abbrev TriadicIndex (d n : ℕ) := Fin d → Fin (3 ^ n)

private noncomputable def childDigits (d : ℕ) : Fin (3 ^ d) ≃ (Fin d → Fin 3) :=
  (Fintype.equivFinOfCardEq (show Fintype.card (Fin d → Fin 3) = 3 ^ d by simp)).symm

/-- Order the children once using the finite type of vectors of ternary digits. -/
noncomputable def triadicChildren (d n : ℕ) :
    TriadicIndex d n × Fin (3 ^ d) ≃ TriadicIndex d (n + 1) :=
  let pair : TriadicIndex d n × Fin (3 ^ d) ≃ (Fin d → Fin (3 ^ n) × Fin 3) :=
    { toFun := fun p i => (p.1 i, childDigits d p.2 i)
      invFun := fun f => (fun i => (f i).1, (childDigits d).symm fun i => (f i).2)
      left_inv := fun p => Prod.ext rfl ((childDigits d).symm_apply_apply p.2)
      right_inv := fun f => by
        funext i
        change ((f i).1, ((childDigits d) ((childDigits d).symm fun k => (f k).2)) i) = f i
        rw [(childDigits d).apply_symm_apply] }
  pair.trans (Equiv.piCongrRight fun _ => finProdFinEquiv.trans (finCongr (pow_succ 3 n).symm))

private theorem triadicChildren_val {d n : ℕ} (k : TriadicIndex d n) (j : Fin (3 ^ d))
    (i : Fin d) : (triadicChildren d n (k, j) i).val = (childDigits d j i).val + 3 * (k i).val :=
  rfl

variable {d : ℕ}

/-- The grid cell corresponding to a subdivision index. -/
@[expose] def triadicCell (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (n : ℕ) (k : TriadicIndex d n) : Set (EuclideanSpace ℝ (Fin d)) :=
  gridCube a (r / 3 ^ n) (by positivity) fun i => (k i : ℤ)

/-- The center of a cell of the triadic subdivision. -/
@[expose] noncomputable def triadicCenter (a : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (n : ℕ) (k : TriadicIndex d n) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => a i + r / 3 ^ n * ((k i : ℝ) + 1 / 2)

theorem cubeCells_eq_image_triadicCell (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (n : ℕ) : cubeCells a r hr n = (Finset.univ.image (triadicCell a hr n)) := by
  classical
  rfl

theorem triadicCell_zero (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (k : TriadicIndex d 0) : triadicCell a hr 0 k = closedCube a r hr := by
  have hz : (WithLp.toLp 2 (fun _ : Fin d => (0 : ℝ)) : EuclideanSpace ℝ (Fin d)) = 0 := by
    ext i
    rfl
  rw [triadicCell, gridCube]
  simp [hz, closedCube]

private theorem triadicCell_eq_preimage_closedBall (a : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) (n : ℕ) (k : TriadicIndex d n) :
    triadicCell a hr n k = WithLp.ofLp ⁻¹'
      closedBall (WithLp.ofLp (triadicCenter a r n k)) (r / 3 ^ n / 2) := by
  rw [triadicCell, gridCube, closedCube]
  congr 2
  funext i
  simp only [triadicCenter, PiLp.add_apply, PiLp.toLp_apply, Int.cast_natCast]
  ring

theorem triadicCell_isClosed (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (n : ℕ) (k : TriadicIndex d n) : IsClosed (triadicCell a hr n k) := by
  rw [triadicCell_eq_preimage_closedBall]
  exact isClosed_closedBall.preimage (PiLp.lipschitzWith_ofLp 2 _).continuous

theorem triadicCenter_mem_cell (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (n : ℕ) (k : TriadicIndex d n) : triadicCenter a r n k ∈ triadicCell a hr n k := by
  rw [triadicCell_eq_preimage_closedBall, mem_preimage, mem_closedBall, dist_self]
  positivity

private theorem triadicCenter_child_apply (a : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (n : ℕ) (k : TriadicIndex d n) (j : Fin (3 ^ d)) (i : Fin d) :
    triadicCenter a r (n + 1) (triadicChildren d n (k, j)) i =
      triadicCenter a r n k i + (((childDigits d j i).val : ℝ) - 1) * (r / 3 ^ (n + 1)) := by
  simp only [triadicCenter, PiLp.toLp_apply, triadicChildren_val, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, pow_succ, ← div_div]
  ring

theorem triadicCell_subset_parent (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (n : ℕ) (k : TriadicIndex d n) (j : Fin (3 ^ d)) :
    triadicCell a hr (n + 1) (triadicChildren d n (k, j)) ⊆ triadicCell a hr n k := by
  rw [triadicCell_eq_preimage_closedBall, triadicCell_eq_preimage_closedBall]
  apply preimage_mono
  apply closedBall_subset_closedBall'
  let t : ℝ := r / 3 ^ (n + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  have hc : dist (WithLp.ofLp (triadicCenter a r (n + 1) (triadicChildren d n (k, j))))
      (WithLp.ofLp (triadicCenter a r n k)) ≤ t := by
    refine (dist_pi_le_iff ht.le).2 fun i => ?_
    have hj : ((childDigits d j i).val : ℝ) ≤ 2 := by
      exact_mod_cast (show (childDigits d j i).val ≤ 2 by
        have := (childDigits d j i).isLt
        omega)
    rw [Real.dist_eq]
    change |triadicCenter a r (n + 1) (triadicChildren d n (k, j)) i -
      triadicCenter a r n k i| ≤ t
    rw [triadicCenter_child_apply, add_sub_cancel_left, abs_mul, abs_of_nonneg ht.le]
    have hj₀ : 0 ≤ ((childDigits d j i).val : ℝ) := by positivity
    have habs : |((childDigits d j i).val : ℝ) - 1| ≤ 1 :=
      abs_le.2 ⟨by linarith only [hj₀], by linarith only [hj]⟩
    simpa only [one_mul] using mul_le_mul_of_nonneg_right habs ht.le
  have hscale : r / 3 ^ n = 3 * t := by
    dsimp [t]
    rw [pow_succ, ← div_div, mul_comm, div_mul_cancel₀ _ (by norm_num)]
  change t / 2 + _ ≤ r / 3 ^ n / 2
  rw [hscale]
  linarith only [hc]

theorem triadicCell_eq_iUnion_children (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (n : ℕ) (k : TriadicIndex d n) :
    triadicCell a hr n k = ⋃ j, triadicCell a hr (n + 1) (triadicChildren d n (k, j)) := by
  refine subset_antisymm ?_ (iUnion_subset (triadicCell_subset_parent a hr n k))
  intro x hx
  let t : ℝ := r / 3 ^ (n + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  have hscale : r / 3 ^ n = 3 * t := by
    dsimp [t]
    rw [pow_succ, ← div_div, mul_comm, div_mul_cancel₀ _ (by norm_num)]
  rw [triadicCell_eq_preimage_closedBall, mem_preimage, mem_closedBall, hscale] at hx
  let Δ i : ℝ := x i - triadicCenter a r n k i
  classical
  let digit (i : Fin d) : Fin 3 := if Δ i ≤ -(t / 2) then 0 else if Δ i ≤ t / 2 then 1 else 2
  refine mem_iUnion.2 ⟨(childDigits d).symm digit, ?_⟩
  rw [triadicCell_eq_preimage_closedBall, mem_preimage, mem_closedBall,
    dist_pi_le_iff (show 0 ≤ t / 2 by positivity)]
  intro i
  have hxi := (dist_pi_le_iff (by positivity)).1 hx i
  change dist (x i) (triadicCenter a r n k i) ≤ 3 * t / 2 at hxi
  rw [Real.dist_eq, abs_le] at hxi
  change dist (x i) (triadicCenter a r (n + 1)
    (triadicChildren d n (k, (childDigits d).symm digit)) i) ≤ t / 2
  rw [Real.dist_eq, triadicCenter_child_apply, (childDigits d).apply_symm_apply, abs_le]
  have he : x.ofLp i - ((triadicCenter a r n k).ofLp i + (((digit i).val : ℝ) - 1) * t) =
      Δ i - (((digit i).val : ℝ) - 1) * t := by
    dsimp [Δ]
    ring
  change -(t / 2) ≤ _ ∧ _ ≤ t / 2
  rw [show r / 3 ^ (n + 1) = t from rfl, he]
  change -(3 * t / 2) ≤ Δ i ∧ Δ i ≤ 3 * t / 2 at hxi
  by_cases h₁ : Δ i ≤ -(t / 2)
  · simp only [digit, ite_eq_left h₁]
    norm_num
    constructor <;> linarith [hxi.1, hxi.2]
  · by_cases h₂ : Δ i ≤ t / 2
    · simp only [digit, ite_eq_right h₁, ite_eq_left h₂]
      norm_num
      exact ⟨le_of_lt (lt_of_not_ge h₁), h₂⟩
    · simp only [digit, ite_eq_right h₁, ite_eq_right h₂]
      norm_num
      constructor <;> linarith [hxi.1, hxi.2]

private theorem triadicCell_sup_dist {a : EuclideanSpace ℝ (Fin d)} {r : ℝ} {hr : 0 < r}
    {n : ℕ} {k : TriadicIndex d n} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ triadicCell a hr n k) (hy : y ∈ triadicCell a hr n k) :
    dist (WithLp.ofLp x) (WithLp.ofLp y) ≤ r / 3 ^ n := by
  rw [triadicCell_eq_preimage_closedBall, mem_preimage, mem_closedBall] at hx hy
  exact (dist_triangle_right _ _ _).trans ((add_le_add hx hy).trans_eq (add_halves _))

theorem dist_le_triadicCell_side_diagonal {a : EuclideanSpace ℝ (Fin d)} {r : ℝ} {hr : 0 < r}
    {n : ℕ} {k : TriadicIndex d n} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ triadicCell a hr n k) (hy : y ∈ triadicCell a hr n k) :
    dist x y ≤ Real.sqrt d * (r / 3 ^ n) := by
  have h := (PiLp.lipschitzWith_toLp 2 (fun _ : Fin d => ℝ)).dist_le_mul
    (WithLp.ofLp x) (WithLp.ofLp y)
  rw [WithLp.toLp_ofLp, WithLp.toLp_ofLp, NNReal.coe_rpow, NNReal.coe_natCast,
    Fintype.card_fin] at h
  have he : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
  rw [he, ← Real.sqrt_eq_rpow] at h
  exact h.trans (mul_le_mul_of_nonneg_left (triadicCell_sup_dist hx hy) (Real.sqrt_nonneg _))

theorem triadicCell_inter_subset_coordinate_face
    (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    {n : ℕ} {k l : TriadicIndex d n} (hkl : k ≠ l) :
    ∃ (i : Fin d) (j : Fin (3 ^ n)), triadicCell a hr n k ∩ triadicCell a hr n l ⊆
      {x | x i = a i + r / 3 ^ n * ((j : ℝ) + 1)} := by
  obtain ⟨i, hi⟩ : ∃ i : Fin d, (k i).val ≠ (l i).val := by
    by_contra! h
    exact hkl (funext fun i => Fin.ext (h i))
  let t : ℝ := r / 3 ^ n
  have ht : 0 < t := by dsimp [t]; positivity
  have hcoord {q : TriadicIndex d n} {x : EuclideanSpace ℝ (Fin d)}
      (hx : x ∈ triadicCell a hr n q) :
      -(t / 2) ≤ x i - triadicCenter a r n q i ∧ x i - triadicCenter a r n q i ≤ t / 2 := by
    rw [triadicCell_eq_preimage_closedBall, mem_preimage, mem_closedBall] at hx
    have H := (dist_pi_le_iff (show 0 ≤ t / 2 by positivity)).1 hx i
    exact abs_le.1 (by rwa [← Real.dist_eq])
  have hface {q p : TriadicIndex d n} (hqp : (q i).val < (p i).val)
      {x : EuclideanSpace ℝ (Fin d)} (hxq : x ∈ triadicCell a hr n q)
      (hxp : x ∈ triadicCell a hr n p) :
      x i = a i + r / 3 ^ n * (((q i).val : ℝ) + 1) := by
    have hpq : (q i : ℝ) + 1 ≤ (p i : ℝ) := by exact_mod_cast hqp
    have hh := mul_le_mul_of_nonneg_left hpq ht.le
    have hgap : t ≤ triadicCenter a r n p i - triadicCenter a r n q i := by
      simp only [triadicCenter, PiLp.toLp_apply, show r / 3 ^ n = t from rfl]
      linarith only [hh]
    have hx : x i = triadicCenter a r n q i + t / 2 := by
      linarith only [(hcoord hxq).2, (hcoord hxp).1, hgap]
    rw [hx]
    simp only [triadicCenter, PiLp.toLp_apply, t]
    ring
  rcases lt_or_gt_of_ne hi with h | h
  · exact ⟨i, k i, fun _ hx => hface h hx.1 hx.2⟩
  · exact ⟨i, l i, fun _ hx => hface h hx.2 hx.1⟩

/-- The depth-`n` cells of the root whose grid indices differ by at most one in each
coordinate. This is the neighbor sum restricted to the available root cells. -/
noncomputable def triadicNeighbors (n : ℕ) (k : TriadicIndex d n) :
    Finset (TriadicIndex d n) :=
  open Classical in
  Finset.univ.filter fun l => ∀ i, (k i).val ≤ (l i).val + 1 ∧ (l i).val ≤ (k i).val + 1

theorem mem_triadicNeighbors {n : ℕ} {k l : TriadicIndex d n} :
    l ∈ triadicNeighbors n k ↔ ∀ i, (k i).val ≤ (l i).val + 1 ∧ (l i).val ≤ (k i).val + 1 := by
  simp only [triadicNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_triadicNeighbors_of_dist_lt {a : EuclideanSpace ℝ (Fin d)} {r : ℝ} {hr : 0 < r}
    {n : ℕ} {k l : TriadicIndex d n} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ triadicCell a hr n k) (hy : y ∈ triadicCell a hr n l)
    (hxy : dist x y < r / 3 ^ n) : l ∈ triadicNeighbors n k := by
  apply mem_triadicNeighbors.2
  intro i
  let t : ℝ := r / 3 ^ n
  let cx := WithLp.ofLp (triadicCenter a r n k)
  let cy := WithLp.ofLp (triadicCenter a r n l)
  have hx' : dist (WithLp.ofLp x) cx ≤ t / 2 := by
    rwa [triadicCell_eq_preimage_closedBall, mem_preimage, mem_closedBall] at hx
  have hy' : dist (WithLp.ofLp y) cy ≤ t / 2 := by
    rwa [triadicCell_eq_preimage_closedBall, mem_preimage, mem_closedBall] at hy
  have hlt : dist cx cy < 2 * t := by
    have := (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin d => ℝ)).dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at this
    have h₁ := dist_triangle_left cx cy (WithLp.ofLp x)
    have h₂ := dist_triangle_right (WithLp.ofLp x) cy (WithLp.ofLp y)
    rw [dist_comm cy (WithLp.ofLp y)] at h₂
    change dist x y < t at hxy
    linarith
  have hcoord := (dist_pi_lt_iff (show 0 < 2 * t by dsimp [t]; positivity)).1 hlt i
  have he : cx i - cy i = t * ((k i : ℝ) - (l i : ℝ)) := by
    simp only [cx, cy, triadicCenter, WithLp.ofLp_toLp, t]
    ring
  rw [Real.dist_eq, he, abs_mul, abs_of_nonneg (show 0 ≤ t by dsimp [t]; positivity),
    mul_comm 2, mul_lt_mul_iff_right₀ (show 0 < t by dsimp [t]; positivity), abs_lt] at hcoord
  constructor
  · by_contra! h
    have hh : (l i : ℝ) + 2 ≤ (k i : ℝ) := by exact_mod_cast (show (l i).val + 2 ≤ (k i).val by omega)
    linarith [hcoord.2]
  · by_contra! h
    have hh : (k i : ℝ) + 2 ≤ (l i : ℝ) := by exact_mod_cast (show (k i).val + 2 ≤ (l i).val by omega)
    linarith [hcoord.1]

theorem triadicCell_subset_closure_triple_of_mem_neighbors
    (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    {n : ℕ} {k l : TriadicIndex d n} (hl : l ∈ triadicNeighbors n k) :
    triadicCell a hr n l ⊆ closure
      (tripleCube (a + WithLp.toLp 2 (fun i => (r / 3 ^ n) * (k i : ℝ)))
        (r / 3 ^ n) (by positivity)) := by
  let t : ℝ := r / 3 ^ n
  let c := WithLp.ofLp (triadicCenter a r n k)
  have ht : 0 < t := by dsimp [t]; positivity
  have hc : dist (WithLp.ofLp (triadicCenter a r n l)) c ≤ t := by
    refine (dist_pi_le_iff ht.le).2 fun i => ?_
    have h₁ : (k i : ℝ) ≤ (l i : ℝ) + 1 := by exact_mod_cast (mem_triadicNeighbors.1 hl i).1
    have h₂ : (l i : ℝ) ≤ (k i : ℝ) + 1 := by exact_mod_cast (mem_triadicNeighbors.1 hl i).2
    have he : triadicCenter a r n l i - c i = ((l i : ℝ) - (k i : ℝ)) * t := by
      simp only [c, t, triadicCenter, WithLp.ofLp_toLp, PiLp.toLp_apply]
      ring
    rw [Real.dist_eq]
    change |triadicCenter a r n l i - c i| ≤ t
    rw [he, abs_mul, abs_of_nonneg ht.le]
    have habs : |(l i : ℝ) - (k i : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    simpa only [one_mul] using mul_le_mul_of_nonneg_right habs ht.le
  let corner : EuclideanSpace ℝ (Fin d) :=
    a + WithLp.toLp 2 (fun i => t * (k i : ℝ)) - WithLp.toLp 2 (fun _ => t)
  have he : (fun i : Fin d => corner i + 3 * t / 2) = c := by
    funext i
    simp only [corner, c, t, triadicCenter, WithLp.ofLp_toLp, PiLp.sub_apply, PiLp.add_apply]
    ring
  rw [tripleCube, openCube]
  change _ ⊆ closure ((PiLp.homeomorph 2 (fun _ : Fin d => ℝ)) ⁻¹'
    ball (fun i => corner i + 3 * t / 2) (3 * t / 2))
  rw [← Homeomorph.preimage_closure, closure_ball _ (by positivity), triadicCell_eq_preimage_closedBall, he]
  exact preimage_mono (closedBall_subset_closedBall' (by linarith only [hc]))

theorem ball_subset_tripleCube_of_mem_triadicCell
    {a : EuclideanSpace ℝ (Fin d)} {r : ℝ} {hr : 0 < r}
    {n : ℕ} {k : TriadicIndex d n} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ triadicCell a hr n k) :
    ball x (r / 3 ^ n) ⊆
      tripleCube (a + WithLp.toLp 2 (fun i => (r / 3 ^ n) * (k i : ℝ)))
        (r / 3 ^ n) (by positivity) := by
  let t : ℝ := r / 3 ^ n
  let c := WithLp.ofLp (triadicCenter a r n k)
  have hx' : dist (WithLp.ofLp x) c ≤ t / 2 := by
    rwa [triadicCell_eq_preimage_closedBall, mem_preimage, mem_closedBall] at hx
  intro y hy
  have hd := (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin d => ℝ)).dist_le_mul y x
  rw [NNReal.coe_one, one_mul] at hd
  have hdist : dist (WithLp.ofLp y) c < 3 * t / 2 := by
    have := dist_triangle (WithLp.ofLp y) (WithLp.ofLp x) c
    linarith [mem_ball.1 hy]
  rw [tripleCube, openCube, mem_preimage, mem_ball]
  convert hdist using 2
  funext i
  simp only [c, triadicCenter, WithLp.ofLp_toLp, PiLp.sub_apply, PiLp.add_apply]
  ring

end MatrixChaos.Spectra.Addresses
