module

public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.cellIndex
public import Algsuperdiff.Section4.Support.Events
public import Mathlib.Data.Set.Card
import AZCondensed.Prelim.Grid.Partition
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators

/-! # Counting pairs of grid centres in the spatial moment argument

A sup-norm distance constraint places the difference of the two integer
indices in a product of integer intervals. -/

public section

open Homogenization Algsuperdiff.Section4.Support

namespace AZCondensed.Maximal

variable {d : ℕ}

private theorem grid_distance_counts (S : Set (Fin d → ℤ)) (hS : S.Finite)
    (j : ℤ) (r : ℝ) (hr : 0 ≤ r) :
    (∀ z : Fin d → ℤ, ({w | w ∈ S ∧
        ‖triadicLatticePoint j z - triadicLatticePoint j w‖ ≤ r}.ncard : ℝ) ≤
          (1 + 2 * r / (3 : ℝ) ^ j) ^ d) ∧
    ({q : (Fin d → ℤ) × (Fin d → ℤ) | q.1 ∈ S ∧ q.2 ∈ S ∧
        ‖triadicLatticePoint j q.1 - triadicLatticePoint j q.2‖ ≤ r}.ncard : ℝ) ≤
          S.ncard * (1 + 2 * r / (3 : ℝ) ^ j) ^ d := by
  classical
  let t : ℤ := ⌊r / (3 : ℝ) ^ j⌋
  let T : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (-t) t)
  have hp : (0 : ℝ) < 3 ^ j := by positivity
  have ht : 0 ≤ t := Int.floor_nonneg.2 (div_nonneg hr hp.le)
  have hcard : ((T : Set (Fin d → ℤ)).ncard : ℝ) ≤ (1 + 2 * r / (3 : ℝ) ^ j) ^ d := by
    have hc : ((Finset.Icc (-t) t).card : ℝ) = 2 * (t : ℝ) + 1 := by
      have hi := Int.card_Icc_of_le (a := -t) (b := t) (by omega)
      exact_mod_cast (show ((Finset.Icc (-t) t).card : ℤ) = 2 * t + 1 by omega)
    rw [Set.ncard_coe_finset]
    dsimp only [T]
    rw [Fintype.card_piFinset_const, Nat.cast_pow, hc]
    apply pow_le_pow_left₀ (by positivity)
    have h := Int.floor_le (r / (3 : ℝ) ^ j)
    change (t : ℝ) ≤ r / (3 : ℝ) ^ j at h
    rw [mul_div_assoc]
    linarith only [h]
  have hmem (z w : Fin d → ℤ)
      (hw : ‖triadicLatticePoint j z - triadicLatticePoint j w‖ ≤ r) :
      z - w ∈ T := by
    dsimp only [T]
    rw [Fintype.mem_piFinset]
    intro i
    have hi := (pi_norm_le_iff_of_nonneg hr).1 hw i
    change ‖(3 : ℝ) ^ j * (z i : ℝ) - (3 : ℝ) ^ j * (w i : ℝ)‖ ≤ r at hi
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hp] at hi
    have habs : |(z i : ℝ) - (w i : ℝ)| ≤ r / (3 : ℝ) ^ j :=
      (le_div_iff₀ hp).2 (by simpa only [mul_comm] using hi)
    have hu : z i - w i ≤ t := Int.le_floor.2 (by
      push_cast
      exact (abs_le.1 habs).2)
    have hl : -(z i - w i) ≤ t := Int.le_floor.2 (by
      push_cast
      linarith only [(abs_le.1 habs).1])
    exact Finset.mem_Icc.2 ⟨by change -t ≤ z i - w i; omega, hu⟩
  constructor
  · intro z
    refine le_trans (Nat.cast_le.2 (Set.ncard_le_ncard_of_injOn
      (fun w : Fin d → ℤ => z - w) (fun w hw => hmem z w hw.2)
      (fun u _ v _ h => sub_right_inj.mp h) T.finite_toSet)) hcard
  · have hle := Set.ncard_le_ncard_of_injOn
      (s := {q : (Fin d → ℤ) × (Fin d → ℤ) | q.1 ∈ S ∧ q.2 ∈ S ∧
        ‖triadicLatticePoint j q.1 - triadicLatticePoint j q.2‖ ≤ r})
      (t := S ×ˢ (T : Set (Fin d → ℤ)))
      (fun q => (q.1, q.1 - q.2))
      (fun q hq => ⟨hq.1, hmem q.1 q.2 hq.2.2⟩)
      (by
        intro u _ v _ huv
        have h₁ := congrArg Prod.fst huv
        have h₂ := congrArg Prod.snd huv
        change u.1 - u.2 = v.1 - v.2 at h₂
        rw [h₁] at h₂
        exact Prod.ext h₁ (sub_right_inj.mp h₂))
      (hS.prod T.finite_toSet)
    rw [Set.ncard_prod] at hle
    exact (Nat.cast_le.2 hle : (_ : ℝ) ≤ _).trans (by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hcard (by positivity))

private theorem grid_card_real {j m : ℤ} (hjm : j ≤ m) :
    ((cellIndex d j m).ncard : ℝ) = (3 : ℝ) ^ ((d : ℤ) * (m - j)) := by
  rw [AZCondensed.Prelim.ncard_cellIndex hjm, Nat.cast_pow, Nat.cast_ofNat,
    ← zpow_natCast, Nat.cast_mul, Int.toNat_of_nonneg (sub_nonneg.mpr hjm)]

private theorem grid_distance_bound (d : ℕ) {c : ℝ} (hc : 0 ≤ c)
    {j l : ℤ} (hjl : j ≤ l) :
    (1 + 2 * (c * (3 : ℝ) ^ l) / (3 : ℝ) ^ j) ^ d ≤
      (1 + 2 * c) ^ d * (3 : ℝ) ^ ((d : ℤ) * (l - j)) := by
  have hp : 1 ≤ (3 : ℝ) ^ (l - j) := by
    exact one_le_zpow₀ (by norm_num) (sub_nonneg.mpr hjl)
  rw [show 2 * (c * (3 : ℝ) ^ l) / (3 : ℝ) ^ j =
      2 * c * (3 : ℝ) ^ (l - j) by
        rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
        ring,
    zpow_mul', zpow_natCast, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  linarith only [hp]

/-- Proposition 6.3 (separated count). For each centre, the number of candidate second centres has
the indicated distance-ball bound and is at most `C 3^(dh)`. The total number of ordered candidate
pairs is at most `C 3^(d(g_b-g_a)) 3^(dh)`. -/
theorem ncard_separated_centre_pairs_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (γ : ℝ) (g₀ : ℤ) (a b : ℕ), a < b →
      let h := blockLength γ
      let g (i : ℕ) := g₀ + (i : ℤ) * h
      let S := cellIndex d (g a - 2) (g b - 2)
      let r := (3 + Real.sqrt d) * (3 : ℝ) ^ g (a + 1)
      (∀ z ∈ S,
        ({w | w ∈ S ∧ ‖triadicLatticePoint (g a - 2) z -
          triadicLatticePoint (g a - 2) w‖ ≤ r}.ncard : ℝ) ≤
            (1 + 2 * r / (3 : ℝ) ^ (g a - 2)) ^ d ∧
        (1 + 2 * r / (3 : ℝ) ^ (g a - 2)) ^ d ≤ C * (3 : ℝ) ^ ((d : ℤ) * h)) ∧
      (S.ncard : ℝ) = (3 : ℝ) ^ ((d : ℤ) * (g b - g a)) ∧
      ({q : (Fin d → ℤ) × (Fin d → ℤ) | q.1 ∈ S ∧ q.2 ∈ S ∧
        ‖triadicLatticePoint (g a - 2) q.1 - triadicLatticePoint (g a - 2) q.2‖ ≤ r}.ncard : ℝ) ≤
          C * (3 : ℝ) ^ ((d : ℤ) * (g b - g a)) * (3 : ℝ) ^ ((d : ℤ) * h) := by
  let c : ℝ := 3 + Real.sqrt d
  let C := (1 + 2 * c) ^ d * (3 : ℝ) ^ ((d : ℤ) * 2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro γ g₀ a b hab h g S r
  have hh : 0 ≤ h := Int.ceil_nonneg (by positivity)
  have hg : Monotone g := fun i k hik => add_le_add_right
    (mul_le_mul_of_nonneg_right (show (i : ℤ) ≤ (k : ℤ) by exact_mod_cast hik) hh) _
  have hgap : g (a + 1) - (g a - 2) = h + 2 := by
    dsimp [g]
    ring
  have hcard : (S.ncard : ℝ) = (3 : ℝ) ^ ((d : ℤ) * (g b - g a)) := by
    have he := grid_card_real (d := d) (show g a - 2 ≤ g b - 2 by
      exact sub_le_sub_right (hg hab.le) 2)
    simpa only [S, sub_sub_sub_cancel_right] using he
  have hS : S.Finite := Set.finite_of_ncard_pos (by
    exact Nat.cast_pos.mp (show 0 < (S.ncard : ℝ) by rw [hcard]; positivity))
  obtain ⟨hnear, hpair⟩ := grid_distance_counts S hS (g a - 2) r (by
    change 0 ≤ c * (3 : ℝ) ^ g (a + 1)
    positivity)
  have hbound : (1 + 2 * r / (3 : ℝ) ^ (g a - 2)) ^ d ≤
      C * (3 : ℝ) ^ ((d : ℤ) * h) := by
    have he := grid_distance_bound d hc (show g a - 2 ≤ g (a + 1) by
      have := hg (Nat.le_succ a)
      omega)
    change (1 + 2 * r / (3 : ℝ) ^ (g a - 2)) ^ d ≤ _ at he
    rw [hgap, mul_add (d : ℤ) h 2, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)] at he
    exact he.trans_eq (by dsimp only [C]; ring)
  refine ⟨fun z _ => ⟨hnear z, hbound⟩, hcard, ?_⟩
  calc
    _ ≤ S.ncard * (1 + 2 * r / (3 : ℝ) ^ (g a - 2)) ^ d := hpair
    _ ≤ S.ncard * (C * (3 : ℝ) ^ ((d : ℤ) * h)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by rw [hcard]; ring

/-- Equation (6.27). The fraction of fine-grid points within the smaller distance threshold of any
fixed fine-grid point is at most `C 3^(-dbh)`. -/
theorem nearby_fine_grid_fraction_le (d : ℕ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (γ : ℝ) (n g₀ : ℤ) (_hg₀ : n + 2 ≤ g₀) (b : ℕ),
      let h := blockLength γ
      let g_b := g₀ + (b : ℤ) * h
      let S := cellIndex d n (g_b - 2)
      ∀ x ∈ S,
        ({w | w ∈ S ∧ ‖triadicLatticePoint n x - triadicLatticePoint n w‖ ≤
          (2 + Real.sqrt d) * (3 : ℝ) ^ g₀}.ncard : ℝ) / S.ncard ≤
            (C₁ * (3 : ℝ) ^ ((d : ℤ) * (g₀ - n))) /
              (3 : ℝ) ^ ((d : ℤ) * (g_b - 2 - n)) ∧
        (C₁ * (3 : ℝ) ^ ((d : ℤ) * (g₀ - n))) /
          (3 : ℝ) ^ ((d : ℤ) * (g_b - 2 - n)) ≤
            C₂ * (3 : ℝ) ^ (-(d : ℤ) * (b : ℤ) * h) := by
  let c : ℝ := 2 + Real.sqrt d
  let C₁ := (1 + 2 * c) ^ d
  let C₂ := C₁ * (3 : ℝ) ^ ((d : ℤ) * 2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨C₁, C₂, by dsimp [C₁]; positivity, by dsimp [C₂, C₁]; positivity, ?_⟩
  intro γ n g₀ hg₀ b h g_b S x _
  have hh : 0 ≤ h := Int.ceil_nonneg (by positivity)
  have hb : 0 ≤ (b : ℤ) * h := mul_nonneg (by positivity) hh
  have hg : n ≤ g_b - 2 := by dsimp [g_b]; omega
  have hcard : (S.ncard : ℝ) = (3 : ℝ) ^ ((d : ℤ) * (g_b - 2 - n)) :=
    grid_card_real hg
  have hS : S.Finite := Set.finite_of_ncard_pos (by
    exact Nat.cast_pos.mp (show 0 < (S.ncard : ℝ) by rw [hcard]; positivity))
  have hnear := (grid_distance_counts S hS n (c * (3 : ℝ) ^ g₀) (by positivity)).1 x
  have hbound := grid_distance_bound d hc (show n ≤ g₀ by omega)
  constructor
  · rw [hcard]
    exact div_le_div_of_nonneg_right (hnear.trans hbound) (by positivity)
  · apply le_of_eq
    rw [mul_div_assoc, ← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
    have he : (d : ℤ) * (g₀ - n) - (d : ℤ) * (g_b - 2 - n) =
        (d : ℤ) * 2 + (-(d : ℤ) * (b : ℤ) * h) := by
      dsimp [g_b]
      ring
    rw [he, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    exact (mul_assoc _ _ _).symm

end AZCondensed.Maximal
