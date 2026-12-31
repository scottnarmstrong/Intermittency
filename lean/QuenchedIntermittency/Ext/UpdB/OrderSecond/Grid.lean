module

public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Variance.Main.Cells
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Oscillation.Sum.Count
import IntermittentField.Inviscid.Cells.Structure
import IntermittentField.Variance.Main.Child
import QuenchedIntermittency.Moments.Second.PairGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The grid of windows of the class sum

`sections/12-order.tex`, Step 8.2. For the depth `N ≥ 4 L₀`, `L₀ = j_d + 10`, the levels
`0 ≤ k ≤ K = ⌊(N - 2) / L₀⌋ - 2` have the windows of scale `-(k + 1) L₀` with centres in
`3 ^ (-(k + 1) L₀ - 2) ℤ^d`; the inner cube of the window `w_k(Q)` contains the cell `Q`. A pair of cells has
separated windows at some level, with a bounded number of partners, or its cells are close.
-/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField

namespace QuenchedIntermittency

variable {d : ℕ}

/-- The number `K + 1` of the levels, `K = ⌊(N - 2) / L₀⌋ - 2`. -/
@[expose] def orderLevels (L₀ : ℕ) (N : ℤ) : ℕ := ((N - 2) / (L₀ : ℤ) - 1).toNat

/-- The scale `-(k + 1) L₀` of the windows of the level `k`. -/
@[expose] def orderLevelScale (L₀ : ℕ) (k : ℕ) : ℤ := -(((k : ℤ) + 1) * L₀)

/-- The index of the cube of side `3 ^ r` (in units of the cells) which contains the cell `y`. -/
@[expose] def orderAncestor (r : ℕ) (y : Fin d → ℤ) : Fin d → ℤ :=
  fun i ↦ (y i + (3 ^ r - 1) / 2) / 3 ^ r

theorem orderAncestor_eq {r : ℕ} {y a : Fin d → ℤ} (h : ∀ i, 2 * |y i - 3 ^ r * a i| < 3 ^ r) :
    orderAncestor r y = a := by
  funext i
  have h₀ : (0 : ℤ) < 3 ^ r := by positivity
  have hodd : (3 : ℤ) ^ r % 2 = 1 := Int.odd_iff.1 (Odd.pow (by decide))
  have h₁ := h i
  obtain ⟨h₂, h₃⟩ := abs_lt.1 (show |y i - 3 ^ r * a i| < (3 ^ r + 1) / 2 by omega)
  unfold orderAncestor
  rw [Int.ediv_eq_iff_of_pos h₀]
  constructor
  · linarith only [h₂, show (3 : ℤ) ^ r + 1 ≤ 2 * ((3 ^ r - 1) / 2) + 2 by omega,
      show 2 * (((3 : ℤ) ^ r + 1) / 2) ≤ 3 ^ r + 1 by omega,
      show ((3 : ℤ) ^ r + 1) / 2 = (3 ^ r - 1) / 2 + 1 by omega]
  · linarith only [h₃, show ((3 : ℤ) ^ r + 1) / 2 + (3 ^ r - 1) / 2 = 3 ^ r by omega]

/-- The ancestor of a cell of the cube `a` is `a`. -/
theorem orderAncestor_crvar2Equiv {n s m : ℤ} (hns : n ≤ s) (hsm : s ≤ m)
    (a : cellIndex d s m) (b : cellIndex d n s) :
    orderAncestor (s - n).toNat (crvar2Equiv hns hsm (a, b)).1 = a.1 := by
  refine orderAncestor_eq fun i ↦ ?_
  have h := (norm_le_pi_norm (latticePt n (crvar2Equiv hns hsm (a, b)).1 - latticePt s a.1) i).trans_lt
    (qisecond_fine_dist hns hsm a b)
  have hs : (3 : ℝ) ^ s = 3 ^ n * 3 ^ (s - n).toNat := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 1
    omega
  simp only [Pi.sub_apply, latticePt, Pi.smul_apply, smul_eq_mul, hs, mul_assoc, ← mul_sub,
    Real.norm_eq_abs, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 3) n), mul_div_assoc] at h
  have h' := lt_of_mul_lt_mul_left h (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) n)
  have : 2 * |((crvar2Equiv hns hsm (a, b)).1 i : ℝ) - 3 ^ (s - n).toNat * a.1 i| < 3 ^ (s - n).toNat := by
    linarith only [h']
  exact_mod_cast this

/-- The scales of the levels: the cells are finer than the inner cubes, and the last level is at a
bounded distance from the scale of the cells. -/
theorem orderLevels_bounds {L₀ : ℕ} (hL : 2 ≤ L₀) {N : ℤ} (hN : 4 * (L₀ : ℤ) ≤ N) :
    0 < orderLevels L₀ N ∧ (∀ k < orderLevels L₀ N, -N + L₀ + 2 ≤ orderLevelScale L₀ k) ∧
      orderLevelScale L₀ (orderLevels L₀ N - 1) ≤ -N + 1 + 2 * L₀ := by
  have hL₀ : (0 : ℤ) < L₀ := by omega
  have h₁ := Int.mul_ediv_add_emod (N - 2) L₀
  have h₂ := Int.emod_nonneg (N - 2) hL₀.ne'
  have h₃ := Int.emod_lt_of_pos (N - 2) hL₀
  obtain ⟨D, hD⟩ : ∃ D : ℤ, D = (N - 2) / (L₀ : ℤ) := ⟨_, rfl⟩
  rw [← hD] at h₁
  have hD₃ : 3 ≤ D := by
    rw [hD]
    exact (Int.le_ediv_iff_mul_le hL₀).2 (by omega)
  have hlev : (orderLevels L₀ N : ℤ) = D - 1 := by
    unfold orderLevels
    rw [← hD]
    omega
  refine ⟨by omega, fun k hk ↦ ?_, ?_⟩
  · have h₄ : (k : ℤ) + 1 ≤ D - 1 := by omega
    have := mul_le_mul_of_nonneg_right h₄ hL₀.le
    unfold orderLevelScale
    linarith only [this, h₁, h₂]
  · have h₄ : ((orderLevels L₀ N - 1 : ℕ) : ℤ) + 1 = D - 1 := by omega
    unfold orderLevelScale
    rw [h₄]
    linarith only [h₁, h₃, show (N - 2) % (L₀ : ℤ) + 1 ≤ L₀ from h₃]

/-- Two windows of scale `l` which are separated, at a distance at most `3 ^ (l - 2 + 2 L₀) / 2`. -/
@[expose] def orderSeparated (jd L₀ : ℕ) (l : ℤ) (a b : Fin d → ℤ) : Prop :=
  (3 : ℝ) ^ (l + jd + 5) < ‖latticePt (l - 2) a - latticePt (l - 2) b‖ ∧
    ‖latticePt (l - 2) a - latticePt (l - 2) b‖ < (3 : ℝ) ^ (l - 2 + ((2 * L₀ : ℕ) : ℤ)) / 2

theorem orderSeparated_symm {jd L₀ : ℕ} {l : ℤ} {a b : Fin d → ℤ} (h : orderSeparated jd L₀ l a b) :
    orderSeparated jd L₀ l b a := by
  unfold orderSeparated at h ⊢
  rwa [norm_sub_rev (latticePt (l - 2) b)]

/-- The distances of two cells and of the centres of two cubes which contain them. -/
private theorem centre_dist {n s m : ℤ} (hns : n ≤ s) (hsm : s ≤ m) (a b : cellIndex d n m) :
    |‖latticePt n a.1 - latticePt n b.1‖ - ‖latticePt s ((crvar2Equiv hns hsm).symm a).1.1 -
      latticePt s ((crvar2Equiv hns hsm).symm b).1.1‖| ≤ (3 : ℝ) ^ s := by
  have h (c : cellIndex d n m) :
      ‖latticePt n c.1 - latticePt s ((crvar2Equiv hns hsm).symm c).1.1‖ < (3 : ℝ) ^ s / 2 := by
    have := qisecond_fine_dist hns hsm ((crvar2Equiv hns hsm).symm c).1 ((crvar2Equiv hns hsm).symm c).2
    rwa [Equiv.apply_symm_apply] at this
  have h₁ := dist_dist_dist_le (latticePt n a.1) (latticePt n b.1)
    (latticePt s ((crvar2Equiv hns hsm).symm a).1.1) (latticePt s ((crvar2Equiv hns hsm).symm b).1.1)
  simp only [dist_eq_norm, Real.norm_eq_abs] at h₁
  linarith only [h₁, h a, h b]

/-- **The classes.** A pair of cells of scale `-N` has close cells, or separated windows at some level. -/
theorem orderSeparated_cover {jd : ℕ} {N : ℤ} (hN : 4 * ((jd + 10 : ℕ) : ℤ) ≤ N)
    (hk : ∀ k : Fin (orderLevels (jd + 10) N), -N ≤ orderLevelScale (jd + 10) k - 2 ∧
      orderLevelScale (jd + 10) k - 2 ≤ -2) (a b : cellIndex d (-N) (-2)) :
    ‖latticePt (-N) a.1 - latticePt (-N) b.1‖ < (3 : ℝ) ^ (-N + ((3 * (jd + 10) : ℕ) : ℤ)) / 2 ∨
      ∃ k : Fin (orderLevels (jd + 10) N), orderSeparated jd (jd + 10) (orderLevelScale (jd + 10) k)
        ((crvar2Equiv (hk k).1 (hk k).2).symm a).1.1 ((crvar2Equiv (hk k).1 (hk k).2).symm b).1.1 := by
  obtain ⟨hpos, -, hlast⟩ := orderLevels_bounds (L₀ := jd + 10) (by omega) hN
  have h3 (i : ℤ) : (0 : ℝ) < 3 ^ i := zpow_pos (by norm_num) i
  have hmono {i j : ℤ} (hij : i ≤ j) : (3 : ℝ) ^ i ≤ 3 ^ j := zpow_le_zpow_right₀ (by norm_num) hij
  have hstep (i : ℤ) : (3 : ℝ) ^ (i + 1) = 3 ^ i * 3 := zpow_add_one₀ (by norm_num) i
  have hD (k : Fin (orderLevels (jd + 10) N)) := centre_dist (hk k).1 (hk k).2 a b
  let δ (k : Fin (orderLevels (jd + 10) N)) : ℝ :=
    ‖latticePt (orderLevelScale (jd + 10) k - 2) ((crvar2Equiv (hk k).1 (hk k).2).symm a).1.1 -
      latticePt (orderLevelScale (jd + 10) k - 2) ((crvar2Equiv (hk k).1 (hk k).2).symm b).1.1‖
  by_cases hex : ∃ k : ℕ, ∃ h : k < orderLevels (jd + 10) N,
      (3 : ℝ) ^ (orderLevelScale (jd + 10) k + jd + 5) < δ ⟨k, h⟩
  · right
    classical
    obtain ⟨hlt, hsep⟩ := Nat.find_spec hex
    refine ⟨⟨Nat.find hex, hlt⟩, hsep, ?_⟩
    obtain ⟨l, hl⟩ : ∃ l : ℤ, l = orderLevelScale (jd + 10) (Nat.find hex) := ⟨_, rfl⟩
    have h₁ := hD ⟨Nat.find hex, hlt⟩
    change |_ - δ ⟨Nat.find hex, hlt⟩| ≤ _ at h₁
    change δ ⟨Nat.find hex, hlt⟩ < _
    simp only [← hl] at h₁ ⊢
    have hup : ‖latticePt (-N) a.1 - latticePt (-N) b.1‖ ≤ 2 * (3 : ℝ) ^ (l + 2 * jd + 15) := by
      by_cases hz : Nat.find hex = 0
      · have hdiam (z : cellIndex d (-N) (-2)) : ‖latticePt (-N) z.1‖ < (3 : ℝ) ^ (-2 : ℤ) / 2 := by
          simpa only [sub_zero] using mem_cube_iff_norm_sub_lt.mp (ivcells_mem_cellIndex.mp z.2)
        have h₂ : (3 : ℝ) ^ (-2 : ℤ) ≤ 3 ^ (l + 2 * jd + 15) :=
          hmono (by rw [hl, hz]; unfold orderLevelScale; push_cast; omega)
        have h₃ : ‖latticePt (-N) a.1 - latticePt (-N) b.1‖ ≤ (3 : ℝ) ^ (-2 : ℤ) :=
          (norm_sub_le _ _).trans ((add_le_add (hdiam a).le (hdiam b).le).trans_eq (add_halves _))
        exact h₃.trans (h₂.trans (le_mul_of_one_le_left (h3 _).le one_le_two))
      · have hlt' : Nat.find hex - 1 < orderLevels (jd + 10) N := by omega
        have hprev : δ ⟨Nat.find hex - 1, hlt'⟩ ≤
            (3 : ℝ) ^ (orderLevelScale (jd + 10) (Nat.find hex - 1) + jd + 5) :=
          le_of_not_gt fun h ↦ Nat.find_min hex (by omega : Nat.find hex - 1 < Nat.find hex) ⟨hlt', h⟩
        have hshift : orderLevelScale (jd + 10) (Nat.find hex - 1) = l + (jd + 10) := by
          rw [hl]
          generalize Nat.find hex = k at hz ⊢
          unfold orderLevelScale
          rw [show ((k - 1 : ℕ) : ℤ) = k - 1 by omega]
          push_cast
          ring
        have h₂ := hD ⟨Nat.find hex - 1, hlt'⟩
        change |_ - δ ⟨Nat.find hex - 1, hlt'⟩| ≤ _ at h₂
        simp only [hshift] at h₂ hprev
        rw [show l + (jd + 10) + jd + 5 = l + 2 * jd + 15 by ring] at hprev
        have h₃ : (3 : ℝ) ^ (l + (jd + 10) - 2) ≤ 3 ^ (l + 2 * jd + 15) := hmono (by omega)
        linarith only [(abs_le.1 h₂).2, hprev, h₃]
    have h₂ : (3 : ℝ) ^ (l - 2) ≤ 3 ^ (l + 2 * jd + 15) := hmono (by omega)
    rw [show l - 2 + ((2 * (jd + 10) : ℕ) : ℤ) = l + 2 * jd + 15 + 1 + 1 + 1 by push_cast; ring, hstep, hstep,
      hstep]
    linarith only [(abs_le.1 h₁).1, hup, h₂, h3 (l + 2 * jd + 15)]
  · left
    push Not at hex
    have hlt : orderLevels (jd + 10) N - 1 < orderLevels (jd + 10) N := by omega
    have h₁ := hex _ hlt
    have h₂ := hD ⟨_, hlt⟩
    change |_ - δ ⟨_, hlt⟩| ≤ _ at h₂
    push_cast at hlast
    have h₃ : (3 : ℝ) ^ (orderLevelScale (jd + 10) (orderLevels (jd + 10) N - 1) + jd + 5) ≤
        3 ^ (-N + 3 * jd + 26) := hmono (by omega)
    have h₄ : (3 : ℝ) ^ (orderLevelScale (jd + 10) (orderLevels (jd + 10) N - 1) - 2) ≤
        3 ^ (-N + 3 * jd + 26) := hmono (by omega)
    have h₅ : (3 : ℝ) ^ (-N + 3 * jd + 26 + 1 + 1) ≤ 3 ^ (-N + ((3 * (jd + 10) : ℕ) : ℤ)) :=
      hmono (by push_cast; omega)
    rw [hstep, hstep] at h₅
    simp only at h₂
    linarith only [(abs_le.1 h₂).2, h₁, h₃, h₄, h₅, h3 (-N + 3 * jd + 26)]

end QuenchedIntermittency
