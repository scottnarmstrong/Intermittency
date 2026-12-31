module

public import AnomalousScaling.Prelim.CountGeo.Paths

/-!
# Path geometry for localized regularity

The count controls the bad-error scales for each eligible lattice point.
The centre can move only across a marked scale. Rounding an arbitrary point
allows its centred cube to be compared with the next larger path cube.
See AZ sections/05-preliminaries.tex:355–369.
-/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions (ShellField)
open scoped ENNReal

namespace AnomalousScaling.Prelim

variable {d : ℕ}

/-- If there is no intervening marked scale, the two path centres coincide. -/
theorem pathCentre_eq_of_noMarkedBetween (T : Finset ℤ) (x : Vec d) {i j : ℤ}
    (hij : i ≤ j) (h : ∀ t ∈ T, t + 2 ≤ j → t + 2 ≤ i) :
    pathCentre T i x = pathCentre T j x := by
  have heq : (T.filter fun t ↦ t + 2 ≤ i) = T.filter fun t ↦ t + 2 ≤ j := by
    ext t
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨ht, hi⟩ ↦ ⟨ht, hi.trans hij⟩, fun ⟨ht, hj⟩ ↦ ⟨ht, h t ht hj⟩⟩
  unfold pathCentre
  rw [heq]

/-- At each lattice point appearing in the count, the number of large errors
is at most the allowed density times the interval length plus the count. -/
theorem card_pathError_gt_le_badScaleCount [NeZero d] (ν : ℝ) (σbar : ℤ → ℝ)
    (T : Finset ℤ) (R : Mat d) (ω : ℤ → ShellField d) {l₀ l₁ m : ℤ}
    {Z : Set (Vec d)} (ϑ : ℝ) (ε : ℤ → ℝ) (h₀ : l₀ ≤ l₁) (p : Fin d → ℤ)
    (hp : ((3 : ℝ) ^ (l₀ - 1) • fun i ↦ (p i : ℝ)) ∈ Z)
    (hfin : badScaleCount ν σbar T R ω l₁ m Z ϑ ε ≠ ∞) :
    ((Finset.Icc l₀ l₁).filter (fun j ↦ ε j < pathError ν σbar T R ω
      ((3 : ℝ) ^ (l₀ - 1) • fun i ↦ (p i : ℝ)) j m)).card ≤
      ϑ * ((l₁ : ℝ) - l₀ + 1) + (badScaleCount ν σbar T R ω l₁ m Z ϑ ε).toReal := by
  let B := ((Finset.Icc l₀ l₁).filter (fun j ↦ ε j < pathError ν σbar T R ω
    ((3 : ℝ) ^ (l₀ - 1) • fun i ↦ (p i : ℝ)) j m)).card
  have h : ENNReal.ofReal ((B : ℝ) - ϑ * ((l₁ : ℝ) - l₀ + 1)) ≤
      badScaleCount ν σbar T R ω l₁ m Z ϑ ε :=
    le_iSup_of_le l₀ (le_iSup_of_le h₀ (le_iSup_of_le p (le_iSup_of_le hp le_rfl)))
  have ht := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_ofReal'] at ht
  change (B : ℝ) ≤ _
  linarith only [(le_max_left ((B : ℝ) - ϑ * ((l₁ : ℝ) - l₀ + 1)) 0).trans ht]

/-- Rounding to the lattice for scale `l` gives a path cube that contains the
off-grid cube. The rounded point is inside the region used for the count. -/
theorem exists_regularity_lattice_cube (T : Finset ℤ) {z x : Vec d} {l l₁ : ℤ}
    (hx : ‖x - z‖ < 14 / 27 * (3 : ℝ) ^ l₁) (hl : l ≤ l₁ - 2) :
    ∃ p : Fin d → ℤ,
      let x' : Vec d := (3 : ℝ) ^ (l - 1) • fun i ↦ (p i : ℝ)
      ‖x' - z‖ < 2 / 3 * (3 : ℝ) ^ l₁ ∧ cube x l ⊆ cube (pathCentre T (l + 1) x') (l + 1) := by
  let a := (3 : ℝ) ^ (l - 1)
  have ha : 0 < a := zpow_pos three_pos _
  let p : Fin d → ℤ := fun i ↦ ⌊x i / a + 1 / 2⌋
  let x' : Vec d := a • fun i ↦ (p i : ℝ)
  refine ⟨p, ?_⟩
  have hround : ‖x' - x‖ ≤ a / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    have h₁ := Int.floor_le (x i / a + 1 / 2)
    have h₂ := Int.lt_floor_add_one (x i / a + 1 / 2)
    rw [Pi.sub_apply, Real.norm_eq_abs]
    change |a * (p i : ℝ) - x i| ≤ a / 2
    rw [show a * (p i : ℝ) - x i = a * ((p i : ℝ) - x i / a) by
      rw [mul_sub, mul_div_cancel₀ _ ha.ne'], abs_mul, abs_of_pos ha]
    have hbound : |(p i : ℝ) - x i / a| ≤ 1 / 2 := by
      change |(⌊x i / a + 1 / 2⌋ : ℝ) - x i / a| ≤ 1 / 2
      rw [abs_le]
      constructor <;> linarith only [h₁, h₂]
    exact (mul_le_mul_of_nonneg_left hbound ha.le).trans_eq (by ring)
  have ha₁ : a ≤ (3 : ℝ) ^ l₁ / 27 := by
    have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show l - 1 ≤ l₁ - 3 by omega)
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0) l₁ 3] at h
    simpa only [a, show (3 : ℝ) ^ (3 : ℤ) = 27 by norm_num] using h
  change ‖x' - z‖ < _ ∧ cube x l ⊆ cube (pathCentre T (l + 1) x') (l + 1)
  constructor
  · have h := norm_sub_le_norm_sub_add_norm_sub x' x z
    have hpos : 0 < (3 : ℝ) ^ l₁ := zpow_pos three_pos _
    linarith only [h, hx, hround, ha₁, hpos]
  · have hc : ‖pathCentre T (l + 1) x' - x'‖ ≤ (3 : ℝ) ^ l / 2 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
      simpa only [Pi.sub_apply, Real.norm_eq_abs, add_sub_cancel_right] using
        abs_pathCentre_sub_le T (l + 1) x' i
    intro y hy
    rw [mem_cube_iff_norm_sub_lt] at hy ⊢
    have h₁ := norm_sub_le_norm_sub_add_norm_sub y x (pathCentre T (l + 1) x')
    have h₂ := norm_sub_le_norm_sub_add_norm_sub x x' (pathCentre T (l + 1) x')
    rw [norm_sub_rev x x', norm_sub_rev x' (pathCentre T (l + 1) x')] at h₂
    have h₃ : (3 : ℝ) ^ l = 3 * a := by
      change (3 : ℝ) ^ l = 3 * (3 : ℝ) ^ (l - 1)
      rw [mul_comm 3]
      rw [← zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0) (l - 1), sub_add_cancel]
    rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
    linarith only [h₁, h₂, h₃, ha, hc, hround, hy]

end AnomalousScaling.Prelim
