module

public import AnomalousScaling.Frozen.Defs.cube
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Defs.Seminorms
import IntermittentField.Exponents.Dimension.Cells

/-! # The pattern of the windows (Section 14.1, Step 2b)

Source: `sections/14b-one.tex:55`. Let `R = ρ + □_{r-1}` be a child of `Q = q + □_r`. In the child `R'`
next to the central one in the first direction, on the side away from `R`, there are `J` windows of
scale `w = r - s₀` in a row, spaced by `⌈4√d⌉` cells, the first of which is concentric with `R'`; so
`3^{s₀} ≥ 45 √d J` suffices. In the coordinates of `Q` the windows depend only on their index and on
the position of `R` in `Q`. -/

public section

open Homogenization Homogenization.Book.Ch02 AnomalousScaling

namespace ScalarMultifractal.One.Blocks

variable {d : ℕ} [NeZero d]

/-- The centre of the window `i`, of scale `-s₀`, for the child of `□_0` with centre `p`. -/
@[expose] noncomputable def windowShift (s₀ : ℕ) (p : Vec d) (i : ℕ) : Vec d :=
  Pi.single 0 ((if 0 < p 0 then -(1 / 3) else 1 / 3) + i * (⌈4 * Real.sqrt d⌉₊ * (3 : ℝ) ^ (-(s₀ : ℤ))))

/-- The centre `x_W` of the window `i` of `(q + □_r, ρ + □_{r-1})`. -/
@[expose] noncomputable def windowCentre (s₀ : ℕ) (r : ℤ) (q ρ : Vec d) (i : ℕ) : Vec d :=
  q + (3 : ℝ) ^ r • windowShift s₀ ((3 : ℝ) ^ (-r) • (ρ - q)) i

/-- `Φ_Q ∘ Ψ_W` depends only on the index of the window and on the position of `R` in `Q`. -/
theorem windowCentre_chart (s₀ : ℕ) (r : ℤ) (q ρ : Vec d) (i : ℕ) (z : Vec d) :
    (3 : ℝ) ^ (-r) • (windowCentre s₀ r q ρ i + (3 : ℝ) ^ (r - s₀) • z - q) =
      windowShift s₀ ((3 : ℝ) ^ (-r) • (ρ - q)) i + (3 : ℝ) ^ (-(s₀ : ℤ)) • z := by
  have h3 : (3 : ℝ) ≠ 0 := three_ne_zero
  rw [windowCentre, add_assoc, add_sub_cancel_left, smul_add, smul_smul, smul_smul, ← zpow_add₀ h3,
    ← zpow_add₀ h3, neg_add_cancel, zpow_zero, one_smul]
  congr 3
  ring

section

variable {s₀ J : ℕ} (hs : 45 * Real.sqrt d * J ≤ (3 : ℝ) ^ s₀) (r : ℤ) (q ρ : Vec d)

include hs

/-- The numbers of the pattern: `N = ⌈4√d⌉`, `W = 3^{r-s₀}`. -/
private theorem pattern_numbers {i : ℕ} (hi : i < J) : ∃ N W : ℝ, 0 < W ∧ W = (3 : ℝ) ^ (r - s₀) ∧
    4 * Real.sqrt d ≤ N ∧ 1 ≤ Real.sqrt d ∧
    2 * (i * (N * W)) + W + 4 * Real.sqrt d * W ≤ (3 : ℝ) ^ (r - 1) ∧
    windowCentre s₀ r q ρ i 0 - q 0 =
      (if 0 < (ρ - q) 0 then -(3 : ℝ) ^ (r - 1) else (3 : ℝ) ^ (r - 1)) + i * (N * W) ∧
    ∀ a, a ≠ 0 → windowCentre s₀ r q ρ i a = q a := by
  have h3 : (3 : ℝ) ≠ 0 := three_ne_zero
  have hr : (0 : ℝ) < 3 ^ r := by positivity
  have hd : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have hW : (3 : ℝ) ^ (r - s₀) = 3 ^ r * 3 ^ (-(s₀ : ℤ)) := by rw [← zpow_add₀ h3]; rfl
  have hr1 : (3 : ℝ) ^ (r - 1) = 3 ^ (r - s₀) * (3 ^ s₀ / 3) := by
    rw [zpow_sub₀ h3, zpow_sub₀ h3, zpow_natCast, zpow_one]; field_simp
  have hN : (⌈4 * Real.sqrt d⌉₊ : ℝ) ≤ 5 * Real.sqrt d :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith only [hd])
  have hiJ : (i : ℝ) + 1 ≤ J := by exact_mod_cast hi
  refine ⟨⌈4 * Real.sqrt d⌉₊, 3 ^ (r - s₀), by positivity, rfl, Nat.le_ceil _, hd, ?_, ?_, fun a ha ↦ ?_⟩
  · have h1 : (i : ℝ) * ⌈4 * Real.sqrt d⌉₊ ≤ i * (5 * Real.sqrt d) := by gcongr
    have h2 : Real.sqrt d * (i + 1) ≤ Real.sqrt d * J := by gcongr
    have h4 : 2 * (i * (⌈4 * Real.sqrt d⌉₊ : ℝ)) + 1 + 4 * Real.sqrt d ≤ 3 ^ s₀ / 3 := by
      have : 0 ≤ Real.sqrt d * i := by positivity
      linarith only [h1, h2, hs, hd, this]
    rw [hr1]
    refine (mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 3 ^ (r - s₀))).trans_eq' ?_
    ring
  · have hp : 0 < ((3 : ℝ) ^ (-r) • (ρ - q)) 0 ↔ 0 < (ρ - q) 0 :=
      mul_pos_iff_of_pos_left (by positivity)
    have h13 : (3 : ℝ) ^ (r - 1) = 3 ^ r * (1 / 3) := by rw [zpow_sub₀ h3, zpow_one]; ring
    rw [windowCentre, windowShift, Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul, hW, h13]
    simp only [hp]
    split_ifs <;> ring
  · rw [windowCentre, windowShift, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne ha, smul_zero,
      add_zero]

/-- The closed windows lie in `Q`. -/
theorem closure_window_subset {i : ℕ} (hi : i < J) :
    closure (cube (windowCentre s₀ r q ρ i) (r - s₀)) ⊆ cube q r := by
  obtain ⟨N, W, hW, hWe, hN, hd, h1, h2, h4⟩ := pattern_numbers hs r q ρ hi
  have hr : (3 : ℝ) ^ r = 3 * 3 ^ (r - 1) := by rw [zpow_sub₀ three_ne_zero, zpow_one]; ring
  have hN0 : 0 ≤ i * (N * W) := by have := (by positivity : 0 ≤ 4 * Real.sqrt d).trans hN; positivity
  have hdW : W ≤ Real.sqrt d * W := le_mul_of_one_le_left hW.le hd
  intro y hy
  rw [IntermittentField.Dimension.closure_cube_eq, mem_closedBall_iff_norm, ← hWe,
    pi_norm_le_iff_of_nonneg (by positivity)] at hy
  rw [mem_cube_iff_norm_sub_lt, pi_norm_lt_iff (by positivity)]
  intro a
  have ha := abs_le.1 (hy a)
  rw [Pi.sub_apply] at ha
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt, hr]
  by_cases h : a = 0
  · subst h
    split_ifs at h2 <;> constructor <;> linarith only [ha.1, ha.2, h1, h2, hN0, hdW, hW]
  · rw [h4 a h] at ha
    constructor <;> linarith only [ha.1, ha.2, h1, hN0, hdW, hW]

/-- The closed windows have a distance at least `2√d 3^w` from `R`. -/
theorem le_vecNorm_window_child {i : ℕ} (hi : i < J) {y z : Vec d}
    (hy : y ∈ closure (cube (windowCentre s₀ r q ρ i) (r - s₀))) (hz : z ∈ closure (cube ρ (r - 1))) :
    2 * Real.sqrt d * (3 : ℝ) ^ (r - s₀) ≤ vecNorm (y - z) := by
  obtain ⟨N, W, hW, hWe, hN, hd, h1, h2, h4⟩ := pattern_numbers hs r q ρ hi
  have hN0 : 0 ≤ i * (N * W) := by have := (by positivity : 0 ≤ 4 * Real.sqrt d).trans hN; positivity
  rw [IntermittentField.Dimension.closure_cube_eq, mem_closedBall_iff_norm] at hy hz
  have ha := abs_le.1 ((norm_le_pi_norm _ 0).trans hy)
  have hb := abs_le.1 ((norm_le_pi_norm _ 0).trans hz)
  rw [Pi.sub_apply] at ha hb
  rw [← hWe] at ha ⊢
  refine le_trans ?_ ((norm_le_pi_norm (y - z) 0).trans (norm_le_vecNorm _))
  rw [Pi.sub_apply, Real.norm_eq_abs, le_abs]
  rw [Pi.sub_apply] at h2
  split_ifs at h2 with h
  · right; linarith only [ha.1, ha.2, hb.1, hb.2, h1, h2, h, hN0]
  · left; linarith only [ha.1, ha.2, hb.1, hb.2, h1, h2, not_lt.1 h, hN0]

end

/-- Two closed windows have a distance at least `2√d 3^w`. -/
theorem le_vecNorm_window_window (s₀ : ℕ) (r : ℤ) (q ρ : Vec d) {i j : ℕ} (hij : i ≠ j) {y z : Vec d}
    (hy : y ∈ closure (cube (windowCentre s₀ r q ρ i) (r - s₀)))
    (hz : z ∈ closure (cube (windowCentre s₀ r q ρ j) (r - s₀))) :
    2 * Real.sqrt d * (3 : ℝ) ^ (r - s₀) ≤ vecNorm (y - z) := by
  have hd : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have hW : (0 : ℝ) < 3 ^ (r - s₀) := by positivity
  have hN : 4 * Real.sqrt d ≤ ⌈4 * Real.sqrt d⌉₊ := Nat.le_ceil _
  have hc : (windowCentre s₀ r q ρ i - windowCentre s₀ r q ρ j) 0 =
      ((i : ℝ) - j) * (⌈4 * Real.sqrt d⌉₊ * 3 ^ (r - s₀)) := by
    rw [windowCentre, windowCentre, add_sub_add_left_eq_sub, ← smul_sub, windowShift, windowShift,
      ← Pi.single_sub, add_sub_add_left_eq_sub, ← sub_mul, Pi.smul_apply, Pi.single_eq_same,
      show (r - s₀ : ℤ) = r + -(s₀ : ℤ) from rfl, zpow_add₀ three_ne_zero, smul_eq_mul]
    ring
  have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    have h := Int.one_le_abs (sub_ne_zero.2 fun h : (i : ℤ) = j ↦ hij (Int.ofNat_inj.1 h))
    have h' : ((1 : ℤ) : ℝ) ≤ ((|(i : ℤ) - j| : ℤ) : ℝ) := Int.cast_le.2 h
    rwa [Int.cast_one, Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h'
  have h2 : 4 * Real.sqrt d * 3 ^ (r - s₀) ≤ |(windowCentre s₀ r q ρ i - windowCentre s₀ r q ρ j) 0| := by
    rw [hc, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ⌈4 * Real.sqrt d⌉₊ * 3 ^ (r - s₀))]
    exact (mul_le_mul_of_nonneg_right hN hW.le).trans (le_mul_of_one_le_left (by positivity) h1)
  rw [IntermittentField.Dimension.closure_cube_eq, mem_closedBall_iff_norm] at hy hz
  have ha := (norm_le_pi_norm _ 0).trans hy
  have hb := (norm_le_pi_norm _ 0).trans hz
  have hdW := mul_le_mul_of_nonneg_right hd hW.le
  refine le_trans ?_ ((norm_le_pi_norm (y - z) 0).trans (norm_le_vecNorm _))
  have h3 : |(windowCentre s₀ r q ρ i - windowCentre s₀ r q ρ j) 0| ≤
      ‖(y - windowCentre s₀ r q ρ i) 0‖ + ‖(z - windowCentre s₀ r q ρ j) 0‖ + ‖(y - z) 0‖ := by
    rw [show (windowCentre s₀ r q ρ i - windowCentre s₀ r q ρ j) 0 = -(y - windowCentre s₀ r q ρ i) 0 +
      (z - windowCentre s₀ r q ρ j) 0 + (y - z) 0 by simp only [Pi.sub_apply]; ring]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg]
    rfl
  linarith only [h2, h3, ha, hb, hdW, hW]

end ScalarMultifractal.One.Blocks
