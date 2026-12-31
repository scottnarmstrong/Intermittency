module

public import AnomalousScaling.SecondOrder.Crude.Chain
public import AnomalousScaling.TwoLevel.Window.Objects
public import AnomalousScaling.TwoLevel.Defs.Config
import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.SecondOrder.Crude.Translate

/-!
# Windows of a three-scale step

The nested windows in AZ `sections/11-second-order.tex:123-129,188`. Translating the
parent to the origin gives the two-level configuration used for each grandchild.
-/

public section

open Homogenization AnomalousScaling.TwoLevel
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace AnomalousScaling.SecondOrder

variable {d : ℕ}

/-- The centre of a grandchild lies on the lattice of its scale. -/
theorem so_dvd_grandCentre {n k₀ k m : ℤ} (h : k₀ ≤ k)
    (i : pairIndex d n k₀ k m) (j : Fin d) :
    (3 : ℤ) ^ (k₀ - 2 - n).toNat ∣ i.1.2 j := by
  have H := dvd_add (i.2.2.1 j)
    ((pow_dvd_pow (3 : ℤ) (show (k₀ - 2 - n).toNat ≤ (k - 2 - n).toNat by omega)).trans
      (i.2.1.1 j))
  rwa [Pi.sub_apply, sub_add_cancel] at H

/-- If two cells lie in the same window of scale `k`, their enclosing windows at every larger
scale coincide. -/
theorem soCentre_enclosing {n k l : ℤ} (hk : n + 2 ≤ k) (hkl : k ≤ l) (y : Fin d → ℤ) :
    soCentre n l (soCentre n k y) = soCentre n l y :=
  soCentre_eq (hk.trans hkl) (soCentre_dvd n l y) (soCentre_sub_mem hk hkl y).2

/-- The window pair containing a fine cell, expressed relative to that cell's parent centre. -/
@[expose] def so_chain_pair (n k₀ k l : ℤ) (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l)
    (y : Fin d → ℤ) : pairIndex d n k₀ k l :=
  ⟨(soCentre n k y - soCentre n l y, soCentre n k₀ y - soCentre n l y),
    soCentre_sub_mem (hs.1.trans hs.2.1) hs.2.2 y, by
      rw [sub_sub_sub_cancel_right]
      exact soCentre_sub_mem hs.1 hs.2.1 y⟩

/-- The fine cell in the parent-centred coordinates of `so_chain_pair`. -/
@[expose] def so_chain_cell (n k₀ k l : ℤ) (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l)
    (y : Fin d → ℤ) : pairCells d n k₀ (so_chain_pair n k₀ k l hs y).1 :=
  ⟨y - soCentre n l y, by
    change y - soCentre n l y - (soCentre n k₀ y - soCentre n l y) ∈ cellIndex d n (k₀ - 2)
    rw [sub_sub_sub_cancel_right]
    exact sub_soCentre_mem hs.1 y⟩

/-- The slope `Σ_s` on the grandchild containing the cell `y`. -/
@[expose] noncomputable def so_chain_slope (M : ABKModel d) {n k₀ k l : ℤ}
    (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l) (y : Fin d → ℤ) (ω : ℤ → ShellField d) : Mat d :=
  windowSlope M hs 1 (latticePt n (soCentre n l y)) (so_chain_pair n k₀ k l hs y) ω

theorem so_chain_grandchild_centres {n k₀ k l m : ℤ}
    (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l) (i : pairIndex d n k₀ k m)
    (y : pairCells d n k₀ i.1) :
    soCentre n k₀ y.1 = i.1.2 ∧ soCentre n k y.1 = i.1.1 ∧
      soCentre n l y.1 = soCentre n l i.1.2 := by
  have hc := soCentre_eq hs.1 (so_dvd_grandCentre hs.2.1 i) y.2
  have hd := soCentre_eq (hs.1.trans hs.2.1) i.2.1.1 (sub_mem_cellIndex (by omega) y.2 i.2.2)
  exact ⟨hc, hd, by rw [← hc, soCentre_enclosing hs.1 (hs.2.1.trans hs.2.2)]⟩

end AnomalousScaling.SecondOrder

namespace AnomalousScaling.SecondOrder

/-- The three consecutive windows form a two-level configuration. Its middle scale is at most
the last scale before the top (`11:114-125`). -/
theorem so_chain_scales {n L' L : ℤ} {h r b J j J₀ s : ℕ} (hh : 0 < h) (hr : r < h)
    (hJ : 1 ≤ J) (hj : 2 * J + 2 ≤ j) (hJ₀ : J₀ = j + J + 1) (hb : J₀ ≤ b)
    (hL' : L' = residueScale n h r ((b : ℤ) - 1 - j))
    (hL : L = residueScale n h r ((b : ℤ) - 1))
    (hs : 2 ≤ s) (hst : s ≤ soTop n L' ((J : ℤ) * h)) :
    let w := (J : ℤ) * h
    let k₀ := soScale n L' L w (s - 2)
    let k := soScale n L' L w (s - 1)
    let l := soScale n L' L w s
    IsTwoScales n h J₀ (j + 3 * J + 3) 0 k₀ k l ∧ k ≤ L' ∧
      (k₀ = n + 2 ∨ ∃ a : ℕ, a ≤ b - 1 ∧ k₀ = residueScale n h r a) := by
  intro w k₀ k l
  change s ≤ soTop n L' w at hst
  have hhZ : (0 : ℤ) < h := by omega
  have hw : 0 < w := mul_pos (by omega) hhZ
  have hb' : J + j + 1 ≤ b := by omega
  have hwL : w ≤ L' - (n + 2) := by
    have := mul_le_mul_of_nonneg_right (show (J : ℤ) ≤ (b : ℤ) - 1 - j by omega) hhZ.le
    rw [hL', residueScale]
    dsimp only [w]
    omega
  have hkL : k ≤ L' := by
    dsimp only [k]
    rw [soScale_of_lt (by omega : 1 ≤ s - 1) (by omega)]
    have : 0 ≤ ((soTop n L' w : ℤ) - 1 - ((s - 1 : ℕ) : ℤ)) * w :=
      mul_nonneg (by omega) hw.le
    omega
  have hprev : n + 2 ≤ k₀ ∧ k₀ + w ≤ k ∧ k < k₀ + 2 * w ∧
      (k₀ = n + 2 ∨ ∃ a : ℕ, a ≤ b - 1 ∧ k₀ = residueScale n h r a) := by
    by_cases hs₂ : s = 2
    · subst s
      have h1 := soScale_one (L := L) hw hwL
      dsimp only [k₀, k]
      rw [show (2 : ℕ) - 2 = 0 by decide, show (2 : ℕ) - 1 = 1 by decide, soScale_zero]
      exact ⟨le_rfl, h1.1, h1.2, Or.inl rfl⟩
    · obtain ⟨a, ha, heq⟩ := soScale_eq_residueScale (L := L) (s := s - 2) hr hJ hb' hL'
        (by omega) (show s - 2 < soTop n L' w by omega)
      have hd := soScale_sub (n := n) (L := L) (s := s - 1) (by omega) (by omega : s - 1 < soTop n L' w)
      rw [show s - 1 - 1 = s - 2 by omega] at hd
      change k = k₀ + w at hd
      change k₀ = residueScale n h r a at heq
      refine ⟨?_, by omega, by omega, Or.inr ⟨a, ha, heq⟩⟩
      rw [heq, residueScale]
      have := mul_nonneg (Int.natCast_nonneg a) hhZ.le
      omega
  have hw₁ : (h : ℤ) ≤ w := le_mul_of_one_le_left hhZ.le (by exact_mod_cast hJ)
  have hw₂ : 2 * w ≤ (J₀ : ℤ) * h := by
    dsimp only [w]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by omega) hhZ.le
  have hN : (j + 2 * (J : ℤ)) * h ≤ ((j + 3 * J + 3 : ℕ) : ℤ) * h := by
    exact mul_le_mul_of_nonneg_right (by omega) hhZ.le
  have hN' : 3 * w ≤ ((j + 3 * J + 3 : ℕ) : ℤ) * h := by
    dsimp only [w]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by omega) hhZ.le
  have hgap : k + h ≤ l ∧ l ≤ k + J₀ * h ∧ l - k₀ ≤ ((j + 3 * J + 3 : ℕ) : ℤ) * h := by
    rcases hst.lt_or_eq with ht | ht
    · have h := soScale_sub (n := n) (L := L) (w := w) hs ht
      change l = k + w at h
      omega
    · have h₁ : k = L' := by dsimp only [k]; rw [ht, soScale_top_sub_one hw hwL]
      have h₂ : l = L := by dsimp only [l]; rw [ht, soScale_top]
      have h₃ : l - k = (j : ℤ) * h := by rw [h₁, h₂, hL, hL', residueScale, residueScale]; ring
      have h₄ : (h : ℤ) ≤ j * h := le_mul_of_one_le_left hhZ.le (by omega)
      have h₅ : (j : ℤ) * h ≤ J₀ * h := mul_le_mul_of_nonneg_right (by omega) hhZ.le
      have he : (j : ℤ) * h + 2 * w = ((j : ℤ) + 2 * J) * h := by dsimp only [w]; ring
      omega
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, Or.inl rfl, ?_, ?_⟩,
    hkL, hprev.2.2.2⟩
  · simpa only [Nat.cast_zero, sub_zero] using hprev.1
  · simpa only [Nat.cast_zero, sub_zero] using hgap.2.2

end AnomalousScaling.SecondOrder
