module

public import MatrixChaos.Frozen.Defs.cubeCells
public import MatrixChaos.Frozen.Defs.openCube

/-! # Triadic cells near an interior point of a cube -/

public section

open Set
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ}

private theorem mem_gridCube_iff {a x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : 0 < t)
    {k : Fin d → ℤ} :
    x ∈ gridCube a t ht k ↔ ∀ i, (k i : ℝ) ≤ (x i - a i) / t ∧
      (x i - a i) / t ≤ (k i : ℝ) + 1 := by
  change dist (WithLp.ofLp x) (fun i => (a + WithLp.toLp 2 (fun i => t * k i)) i + t / 2)
    ≤ t / 2 ↔ _
  rw [dist_pi_le_iff (by positivity)]
  simp only [PiLp.add_apply, Real.dist_eq, abs_le]
  refine forall_congr' fun i => ?_
  rw [le_div_iff₀ ht, div_le_iff₀ ht]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

private theorem mem_openCube_iff {a x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r) :
    x ∈ openCube a r hr ↔ ∀ i, 0 < x i - a i ∧ x i - a i < r := by
  change dist (WithLp.ofLp x) (fun i => a i + r / 2) < r / 2 ↔ _
  rw [dist_pi_lt_iff (by positivity)]
  simp only [Real.dist_eq, abs_lt]
  refine forall_congr' fun i => ?_
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

private theorem floor_gridCube {a x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : 0 < t) :
    x ∈ gridCube a t ht (fun i => ⌊(x i - a i) / t⌋) :=
  (mem_gridCube_iff ht).2 fun _ => ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩

private theorem floor_gridCube_mem_cubeCells {a x : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hr : 0 < r) {N : ℕ} (hx : x ∈ openCube a r hr) :
    gridCube a (r / 3 ^ N) (by positivity) (fun i => ⌊(x i - a i) / (r / 3 ^ N)⌋) ∈
      cubeCells a r hr N := by
  classical
  let t : ℝ := r / 3 ^ N
  have ht : 0 < t := by dsimp [t]; positivity
  let k (i : Fin d) : ℤ := ⌊(x i - a i) / t⌋
  have hk (i : Fin d) : 0 ≤ k i ∧ k i < ((3 ^ N : ℕ) : ℤ) := by
    obtain ⟨hpos, hlt⟩ := (mem_openCube_iff hr).1 hx i
    refine ⟨Int.floor_nonneg.2 (div_nonneg hpos.le ht.le), Int.floor_lt.2 ?_⟩
    rw [div_lt_iff₀ ht]
    push_cast
    change _ < 3 ^ N * (r / 3 ^ N)
    rwa [mul_comm, div_mul_cancel₀ _ (by positivity)]
  let j (i : Fin d) : Fin (3 ^ N) :=
    ⟨(k i).toNat, by exact_mod_cast (show ((k i).toNat : ℤ) < ((3 ^ N : ℕ) : ℤ) by
        rw [Int.toNat_of_nonneg (hk i).1]
        exact (hk i).2)⟩
  apply Finset.mem_image.2
  refine ⟨j, Finset.mem_univ _, ?_⟩
  congr 1
  funext i
  exact Int.toNat_of_nonneg (hk i).1

private theorem dist_le_sqrt_card_mul {x y : EuclideanSpace ℝ (Fin d)} {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ i, |x i - y i| ≤ b) : dist x y ≤ Real.sqrt d * b := by
  rw [PiLp.dist_eq_of_L2, ← Real.sqrt_sq hb, ← Real.sqrt_mul (Nat.cast_nonneg d)]
  apply Real.sqrt_le_sqrt
  calc
    ∑ i, dist (x i) (y i) ^ 2 ≤ ∑ _ : Fin d, b ^ 2 := by
      exact Finset.sum_le_sum fun i _ => by
        rw [Real.dist_eq]
        gcongr
        exact h i
    _ = _ := by simp

private theorem gridCube_subset_ball_of_shift {a x : EuclideanSpace ℝ (Fin d)}
    {t : ℝ} (ht : 0 < t) (hd : 0 < d) {k j : Fin d → ℤ}
    (hx : x ∈ gridCube a t ht k) (hj : ∀ i, k i - 1 ≤ j i ∧ j i ≤ k i + 1) :
    gridCube a t ht j ⊆ Metric.ball x (3 * Real.sqrt d * t) := by
  intro y hy
  have hxy : ∀ i, |y i - x i| ≤ 2 * t := by
    intro i
    obtain ⟨hx₁, hx₂⟩ := (mem_gridCube_iff ht).1 hx i
    obtain ⟨hy₁, hy₂⟩ := (mem_gridCube_iff ht).1 hy i
    rw [le_div_iff₀ ht] at hx₁ hy₁
    rw [div_le_iff₀ ht] at hx₂ hy₂
    have hl : (k i : ℝ) - 1 ≤ (j i : ℝ) := by exact_mod_cast (hj i).1
    have hu : (j i : ℝ) ≤ (k i : ℝ) + 1 := by exact_mod_cast (hj i).2
    have hl' := mul_le_mul_of_nonneg_right hl ht.le
    have hu' := mul_le_mul_of_nonneg_right hu ht.le
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine Metric.mem_ball.2 ((dist_le_sqrt_card_mul (by positivity) hxy).trans_lt ?_)
  have hp : 0 < Real.sqrt (d : ℝ) * t := mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hd)) ht
  linarith

/-- An interior point belongs to a cell of the triadic subdivision contained in a
Euclidean ball of radius three times the cell diagonal. -/
theorem exists_cubeCells_mem_subset_ball {a x : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hr : 0 < r) (hd : 0 < d) (N : ℕ) (hx : x ∈ openCube a r hr) :
    ∃ Q ∈ cubeCells a r hr N,
      x ∈ Q ∧ Q ⊆ Metric.ball x (3 * Real.sqrt d * (r / 3 ^ N)) := by
  let t : ℝ := r / 3 ^ N
  have ht : 0 < t := by dsimp [t]; positivity
  let k (i : Fin d) : ℤ := ⌊(x i - a i) / t⌋
  refine ⟨gridCube a t ht k, floor_gridCube_mem_cubeCells hr hx, floor_gridCube ht, ?_⟩
  exact gridCube_subset_ball_of_shift ht hd (k := k) (floor_gridCube ht) (fun _ => by omega)

/-- Near an interior point the ball of one cell side is covered by at most
`3 ^ d` cells, each within three cell diagonals of the point. -/
theorem exists_cubeCells_cover_ball {a x : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hr : 0 < r) (hd : 0 < d) (N : ℕ) (hx : Metric.ball x (r / 3 ^ N) ⊆ openCube a r hr) :
    ∃ S : Finset (Set (EuclideanSpace ℝ (Fin d))), S ⊆ cubeCells a r hr N ∧
      S.card ≤ 3 ^ d ∧ Metric.ball x (r / 3 ^ N) ⊆ ⋃ Q ∈ S, Q ∧
      ∀ Q ∈ S, Q ⊆ Metric.ball x (3 * Real.sqrt d * (r / 3 ^ N)) := by
  classical
  let t : ℝ := r / 3 ^ N
  have ht : 0 < t := by dsimp [t]; positivity
  let k (i : Fin d) : ℤ := ⌊(x i - a i) / t⌋
  let cell (j : Fin d → Fin 3) := gridCube a t ht fun i => k i + (j i : ℤ) - 1
  let S := (Finset.univ.image cell).filter (· ∈ cubeCells a r hr N)
  refine ⟨S, fun Q hQ => (Finset.mem_filter.1 hQ).2, ?_, ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))
  · intro y hy
    let l (i : Fin d) : ℤ := ⌊(y i - a i) / t⌋
    have hl (i : Fin d) : k i - 1 ≤ l i ∧ l i ≤ k i + 1 := by
      have hxy := (PiLp.dist_apply_le y x i).trans_lt (Metric.mem_ball.1 hy)
      rw [Real.dist_eq, abs_lt] at hxy
      constructor
      · apply Int.le_floor.2
        rw [Int.cast_sub, Int.cast_one, le_div_iff₀ ht]
        have hfloor := (le_div_iff₀ ht).1 (Int.floor_le ((x i - a i) / t))
        change (k i : ℝ) * t ≤ x i - a i at hfloor
        linarith [hxy.1]
      · apply Int.floor_le_iff.2
        rw [Int.cast_add, Int.cast_one, div_lt_iff₀ ht]
        have hfloor := (div_lt_iff₀ ht).1 (Int.lt_floor_add_one ((x i - a i) / t))
        change x i - a i < ((k i : ℝ) + 1) * t at hfloor
        linarith [hxy.2]
    let j (i : Fin d) : Fin 3 := ⟨(l i - k i + 1).toNat, by
      have h := hl i
      omega⟩
    have hj : (fun i => k i + (j i : ℤ) - 1) = l := by
      funext i
      have h := hl i
      change k i + ((l i - k i + 1).toNat : ℤ) - 1 = l i
      omega
    refine mem_iUnion.2 ⟨cell j, mem_iUnion.2 ⟨Finset.mem_filter.2 ⟨
      Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩⟩
    · simpa only [cell, hj] using floor_gridCube_mem_cubeCells hr (hx hy)
    · simpa only [cell, hj] using floor_gridCube (a := a) (x := y) ht
  · intro Q hQ
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hQ).1
    apply gridCube_subset_ball_of_shift ht hd (k := k) (floor_gridCube ht)
    intro i
    have h := (j i).isLt
    omega

end MatrixChaos
