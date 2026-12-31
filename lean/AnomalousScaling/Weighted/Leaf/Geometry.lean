module

public import AnomalousScaling.Weighted.Defs.Window
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Weighted.Basic.Pullback

/-!
# Roots at the children of a robust window

The marked scales for the application of the root moment bound in AZ 08:660.
-/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

/-- At each child of the base window the parent scale is a root cutoff.
The same initial segment of the residue scales is adapted to every child. -/
theorem leaf_child_roots {d h r b Nstar : ℕ} (hNstar : 1 ≤ Nstar) (n : ℤ)
    (j : Fin d → ℤ) :
    let L := residueScale n h r ((b : ℤ) + 1)
    let w := baseWindow d L
    let v := childWindow h w j
    let T := (Finset.range (b + 1)).image (fun k : ℕ ↦ residueScale n h r k)
    v.scale = residueScale n h r b ∧
      n + 2 ≤ v.scale ∧
      IsRoot h Nstar v L T ∧ IsAdapted n h r b T ∧
      ∃ z : Fin d → ℤ, v.centre = (3 : ℝ) ^ (v.scale - 2) • fun i ↦ (z i : ℝ) := by
  classical
  intro L w v T
  have hv : v.scale = residueScale n h r b := by
    change L - (h : ℤ) = _
    simp only [L, residueScale, add_mul, one_mul]
    omega
  have hL : L = v.scale + h := by
    change L = L - (h : ℤ) + h
    omega
  have hvT : v.scale ∈ T := by
    rw [hv]
    exact Finset.mem_image.2 ⟨b, Finset.mem_range.2 (Nat.lt_succ_self _), rfl⟩
  have hscale {k : ℕ} (hk : k ≤ b) : residueScale n h r k ∈ T :=
    Finset.mem_image.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hk), rfl⟩
  refine ⟨hv, ?_, ⟨?_, ?_, hvT, ?_⟩, ⟨fun k _ hk ↦ hscale hk, fun _ ↦ hscale (Nat.zero_le _)⟩,
    j, ?_⟩
  · rw [hv, residueScale]
    have hr : (0 : ℤ) ≤ r := Int.natCast_nonneg _
    have hb : (0 : ℤ) ≤ (b : ℤ) * h := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    omega
  · rw [hL]
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  · rw [hL]
    have hN : (1 : ℤ) ≤ (Nstar : ℤ) := by exact_mod_cast hNstar
    exact add_le_add_right (le_mul_of_one_le_left (Int.natCast_nonneg h) hN) _
  · intro s hs t ht hst
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 ht
    have hkm : k ≠ m := fun e ↦ hst (congrArg (fun q : ℕ ↦ residueScale n h r q) e)
    have hdiff : (residueScale n h r k - residueScale n h r m) = ((k : ℤ) - m) * h := by
      unfold residueScale
      ring
    rw [hdiff, abs_mul, abs_of_nonneg (Int.natCast_nonneg h)]
    apply le_mul_of_one_le_left (Int.natCast_nonneg _)
    have hne : (k : ℤ) - (m : ℤ) ≠ 0 := by omega
    have hpos := abs_pos.2 hne
    omega
  · change 0 + (3 : ℝ) ^ (v.scale - 2) • (fun i ↦ (j i : ℝ)) = _
    exact zero_add _
end AnomalousScaling.Weighted
