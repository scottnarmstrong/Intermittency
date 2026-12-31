module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.cube
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Measurable

/-!
# Covering the cells that meet a compact subset by the inner cubes of the windows `(Id, x, -(k+3))` (08:178-179)

Every cell of scale `-n`, `n ≥ k + 5`, meeting the closed sup-norm ball of radius `N 3^{-(k+5)}` has its centre in the
inner cube `3^{-(k+5)} m + □_{-(k+5)}` for one `m ∈ ℤ^d` with `|m_i| ≤ N` (the windows `v = (Id, x, -(k+3))`,
`x = 3^{-(k+5)} m`). `k = 0`, `N = 61` covers `½D = (-1/4, 1/4)^d`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Set

namespace IntermittentField

variable {d : ℕ}

/-- Nearest multiple of an odd number: `y = q m + r` with `2|r| < q`, and `m` is bounded by `y / q`. -/
theorem exosc_split_int_le (t N : ℕ) (y : ℤ) (hy : 2 * |y| < 3 ^ t * (2 * N + 1)) :
    ∃ m : ℤ, |m| ≤ N ∧ 2 * |y - 3 ^ t * m| < 3 ^ t := by
  obtain ⟨h, hh⟩ : Odd ((3 : ℤ) ^ t) := Odd.pow (by decide)
  have hq : (0 : ℤ) < 3 ^ t := by positivity
  set q : ℤ := 3 ^ t with hqd
  have h1 := Int.emod_def (y + h) q
  have h2 := Int.emod_nonneg (y + h) hq.ne'
  have h3 := Int.emod_lt_of_pos (y + h) hq
  refine ⟨(y + h) / q, ?_, ?_⟩
  · set m := (y + h) / q
    have hr : |y - q * m| ≤ h := by rw [abs_le]; constructor <;> nlinarith
    have : |q * m| ≤ |y| + h := by
      have := abs_sub_abs_le_abs_sub (q * m) y
      rw [abs_sub_comm] at this
      linarith
    rw [abs_mul, abs_of_pos hq] at this
    by_contra hc
    have h4 : (N : ℤ) + 1 ≤ |m| := by omega
    nlinarith [abs_nonneg y, abs_nonneg m, mul_le_mul_of_nonneg_left h4 hq.le]
  · have : |y - q * ((y + h) / q)| ≤ h := by rw [abs_le]; constructor <;> nlinarith
    omega

/-- The case `N = 61` of `exosc_split_int_le`. -/
theorem exosc_split_int (t : ℕ) (y : ℤ) (hy : 4 * |y| < 243 * 3 ^ t + 4) :
    ∃ m : ℤ, |m| ≤ 61 ∧ 2 * |y - 3 ^ t * m| < 3 ^ t :=
  exosc_split_int_le t 61 y (by
    have : (1 : ℤ) ≤ 3 ^ t := one_le_pow₀ (by norm_num)
    push_cast
    rcases this.eq_or_lt with h | h
    · rw [← h] at hy ⊢; omega
    · omega)

/-- The cell lattice of scale `-(t+k+5)` in `□_{-(k+5)}`: the centre of a cell near the closed ball of radius
`N 3^{-(k+5)}` lies in an inner cube of one of the windows `(Id, 3^{-(k+5)} m, -(k+3))`, `|m_i| ≤ N`. -/
theorem exosc_cell_window_gen (t k N : ℕ) {W : Set (Vec d)}
    (hW : W ⊆ Metric.closedBall 0 ((N : ℝ) / 3 ^ (k + 5))) {y : Fin d → ℤ}
    (hy : (cube (latticePt (-((t : ℤ) + (k + 5))) y) (-((t : ℤ) + (k + 5))) ∩ W).Nonempty) :
    ∃ m : Fin d → ℤ, (∀ i, |m i| ≤ N) ∧
      (fun i ↦ y i - 3 ^ t * m i) ∈ cellIndex d (-((t : ℤ) + (k + 5))) (-((k : ℤ) + 5)) := by
  obtain ⟨x, hxc, hxW⟩ := hy
  have hxb := mem_closedBall_zero_iff.1 (hW hxW)
  rw [mem_cube_iff_norm_sub_lt] at hxc
  have hq : (0 : ℝ) < 3 ^ (-((t : ℤ) + (k + 5))) := zpow_pos (by norm_num) _
  have h3 : (3 : ℝ) ^ (-((t : ℤ) + (k + 5))) * 3 ^ t = 3 ^ (-((k : ℤ) + 5)) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; ring
  have h5 : (3 : ℝ) ^ (-((k : ℤ) + 5)) = (3 ^ (k + 5))⁻¹ := by
    rw [zpow_neg, ← zpow_natCast]; push_cast; rfl
  have hk : (3 : ℝ) ^ (-((t : ℤ) + (k + 5))) * (3 ^ t * 3 ^ (k + 5)) = 1 := by
    rw [← mul_assoc, h3, h5, inv_mul_cancel₀ (by positivity)]
  have hb : ∀ i, 2 * |y i| < 3 ^ t * (2 * N + 1) := by
    intro i
    have h1 := (norm_le_pi_norm (x - latticePt (-((t : ℤ) + (k + 5))) y) i).trans_lt hxc
    have h2 := (norm_le_pi_norm x i).trans hxb
    simp only [latticePt, Pi.sub_apply, Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul] at h1 h2
    have h6 : (3 : ℝ) ^ (-((t : ℤ) + (k + 5))) * |(y i : ℝ)| <
        N / 3 ^ (k + 5) + 3 ^ (-((t : ℤ) + (k + 5))) / 2 := by
      have := abs_sub_abs_le_abs_sub (3 ^ (-((t : ℤ) + (k + 5))) * (y i : ℝ)) (x i)
      rw [abs_mul, abs_of_pos hq] at this
      rw [abs_sub_comm] at h1
      linarith
    have h4 : 2 * |(y i : ℝ)| < 3 ^ t * (2 * N) + 1 := by
      have := mul_lt_mul_of_pos_right h6 (show (0 : ℝ) < 3 ^ t * 3 ^ (k + 5) by positivity)
      have e : ((N : ℝ) / 3 ^ (k + 5) + 3 ^ (-((t : ℤ) + (k + 5))) / 2) * (3 ^ t * 3 ^ (k + 5)) =
          3 ^ t * N + 1 / 2 := by
        rw [add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, hk]
        field_simp
      rw [e, mul_right_comm, hk, one_mul] at this
      linarith
    have h7 : 2 * |y i| < 3 ^ t * (2 * N) + 1 := by exact_mod_cast h4
    have : (1 : ℤ) ≤ 3 ^ t := one_le_pow₀ (by norm_num)
    rw [mul_add, mul_one]
    omega
  choose m hm1 hm2 using fun i ↦ exosc_split_int_le t N (y i) (hb i)
  refine ⟨m, hm1, ?_⟩
  simp only [cellIndex, Set.mem_ofPred_eq, mem_openCubeSet_originCube_iff]
  intro i
  have h2 : (2 : ℝ) * |(y i : ℝ) - 3 ^ t * m i| < 3 ^ t := by exact_mod_cast hm2 i
  have h4 := abs_lt.1 (show |(y i : ℝ) - 3 ^ t * m i| < 3 ^ t / 2 by linarith)
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [← h3]
  constructor <;> nlinarith [h4.1, h4.2, hq]

/-- The cell lattice of scale `-(t+5)` in `□_{-5}`: the centre of a cell near `½D` lies in an inner cube of one of the
windows `(Id, 3^{-5} m, -3)`. -/
theorem exosc_cell_window (t : ℕ) {y : Fin d → ℤ}
    (hy : (cube (latticePt (-((t : ℤ) + 5)) y) (-((t : ℤ) + 5)) ∩ Metric.ball (0 : Vec d) (1 / 4)).Nonempty) :
    ∃ m : Fin d → ℤ, (∀ i, |m i| ≤ 61) ∧ (fun i ↦ y i - 3 ^ t * m i) ∈ cellIndex d (-((t : ℤ) + 5)) (-5) := by
  have hW : Metric.ball (0 : Vec d) (1 / 4) ⊆ Metric.closedBall 0 (((61 : ℕ) : ℝ) / 3 ^ (0 + 5)) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))
  simpa using exosc_cell_window_gen t 0 61 hW (y := y) (by simpa using hy)

/-- A nonnegative function summed over the cells meeting `W` is at most its sum over the cells of the inner cubes of the
`(2N+1)^d` windows `(Id, 3^{-(k+5)} m, -(k+3))`. -/
theorem exosc_finsum_cover_gen (t k N : ℕ) {W : Set (Vec d)}
    (hW : W ⊆ Metric.closedBall 0 ((N : ℝ) / 3 ^ (k + 5))) (g : (Fin d → ℤ) → ℝ) (hg : ∀ y, 0 ≤ g y) :
    ∑ᶠ y ∈ {y ∈ cellIndex d (-((t : ℤ) + (k + 5))) 0 |
        (cube (latticePt (-((t : ℤ) + (k + 5))) y) (-((t : ℤ) + (k + 5))) ∩ W).Nonempty}, g y ≤
      ∑ m ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) N),
        ∑ᶠ z ∈ cellIndex d (-((t : ℤ) + (k + 5))) (-((k : ℤ) + 5)), g fun i ↦ 3 ^ t * m i + z i := by
  classical
  set Y := {y ∈ cellIndex d (-((t : ℤ) + (k + 5))) 0 |
    (cube (latticePt (-((t : ℤ) + (k + 5))) y) (-((t : ℤ) + (k + 5))) ∩ W).Nonempty} with hY
  have hYf : Y.Finite := (finite_cellIndex d _ 0).subset fun y hy ↦ hy.1
  have hZf := finite_cellIndex d (-((t : ℤ) + (k + 5))) (-((k : ℤ) + 5))
  have hmz : ∀ y ∈ Y, ∃ m : Fin d → ℤ, (∀ i, |m i| ≤ N) ∧
      (fun i ↦ y i - 3 ^ t * m i) ∈ cellIndex d (-((t : ℤ) + (k + 5))) (-((k : ℤ) + 5)) :=
    fun y hy ↦ exosc_cell_window_gen t k N hW hy.2
  choose! m hm1 hm2 using hmz
  rw [finsum_mem_eq_finite_toFinset_sum _ hYf]
  simp only [finsum_mem_eq_finite_toFinset_sum _ hZf]
  rw [← Finset.sum_product']
  set φ : (Fin d → ℤ) → (Fin d → ℤ) × (Fin d → ℤ) := fun y ↦ (m y, fun i ↦ y i - 3 ^ t * m y i) with hφ
  have hinj : Set.InjOn φ (hYf.toFinset : Set (Fin d → ℤ)) := by
    intro y _ y' _ h
    simp only [hφ, Prod.mk.injEq] at h
    funext i
    have := congrFun h.2 i
    have h1 := congrFun h.1 i
    rw [h1] at this
    linarith
  calc ∑ y ∈ hYf.toFinset, g y
      = ∑ y ∈ hYf.toFinset, g (fun i ↦ 3 ^ t * (φ y).1 i + (φ y).2 i) :=
        Finset.sum_congr rfl fun y _ ↦ congrArg g (funext fun i ↦ by simp [hφ])
    _ = ∑ p ∈ hYf.toFinset.image φ, g (fun i ↦ 3 ^ t * p.1 i + p.2 i) :=
        (Finset.sum_image (f := fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ g fun i ↦ 3 ^ t * p.1 i + p.2 i) hinj).symm
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ hg _
      intro p hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hp
      have hy' : y ∈ Y := hYf.mem_toFinset.1 hy
      refine Finset.mem_product.2 ⟨?_, ?_⟩
      · simp only [Fintype.mem_piFinset, Finset.mem_Icc]
        exact fun i ↦ abs_le.1 (hm1 y hy' i)
      · exact hZf.mem_toFinset.2 (hm2 y hy')

/-- A nonnegative function summed over the cells meeting `½D` is at most its sum over the cells of the inner cubes of the
`(2·61+1)^d` windows `(Id, 3^{-5} m, -3)`. -/
theorem exosc_finsum_cover (t : ℕ) (g : (Fin d → ℤ) → ℝ) (hg : ∀ y, 0 ≤ g y) :
    ∑ᶠ y ∈ {y ∈ cellIndex d (-((t : ℤ) + 5)) 0 |
        (cube (latticePt (-((t : ℤ) + 5)) y) (-((t : ℤ) + 5)) ∩ Metric.ball (0 : Vec d) (1 / 4)).Nonempty}, g y ≤
      ∑ m ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-61 : ℤ) 61),
        ∑ᶠ z ∈ cellIndex d (-((t : ℤ) + 5)) (-5), g fun i ↦ 3 ^ t * m i + z i := by
  have hW : Metric.ball (0 : Vec d) (1 / 4) ⊆ Metric.closedBall 0 (((61 : ℕ) : ℝ) / 3 ^ (0 + 5)) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))
  simpa using exosc_finsum_cover_gen t 0 61 hW g hg

end IntermittentField
