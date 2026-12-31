module

public import AnomalousScaling.Prelim.Defs.Paths
import AnomalousScaling.Prelim.RegAB.PathGeometry
import AnomalousScaling.Root.CountA.Rounding
import Mathlib.Tactic.Linarith

/-!
# The number of far bad scales in the band

The comparison in `sections/07-root.tex:413–417` uses the full path error
at the rounded point, and the number of far bad scales is an integer.
-/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions (ShellField)
open scoped ENNReal

namespace AnomalousScaling.Root

open Classical in
/-- If the density allowance for the full band is at most `1/2`, the
preliminary excess count multiplied by two bounds the number of far bad
scales at a point. The region of the excess count must contain the point
rounded to the lattice at the bottom of the band. -/
theorem countA_far_band_card_le {d : ℕ} [NeZero d] (ν : ℝ) (σbar : ℤ → ℝ)
    {T : Finset ℤ} (R : Mat d) (ω : ℤ → ShellField d)
    {l₀ l₁ c₀ : ℤ} (hscale : l₁ + 2 ≤ l₀) (hmarked : l₁ ∈ T)
    (z : Vec d) {Z : Set (Vec d)}
    (hz : ((3 : ℝ) ^ (l₁ + 1) • fun j ↦
      (⌊z j / (3 : ℝ) ^ (l₁ + 1) + 1 / 2⌋ : ℝ)) ∈ Z)
    {ϑ ε : ℝ} (hsmall : ϑ * ((l₀ : ℝ) - (l₁ + 2 : ℤ) + 1) ≤ 1 / 2)
    (F : ℤ → ℝ) (hF : ∀ i ∈ Finset.Icc (l₁ + 2) l₀, F i ≤ pathError ν σbar T R ω z i c₀)
    (hfin : badScaleCount ν σbar T R ω l₀ c₀ Z ϑ (fun _ ↦ ε) ≠ ∞) :
    (((Finset.Icc (l₁ + 2) l₀).filter (fun i ↦ ε < F i)).card : ℝ) ≤
      2 * (badScaleCount ν σbar T R ω l₀ c₀ Z ϑ (fun _ ↦ ε)).toReal := by
  let p : Fin d → ℤ := fun j ↦ ⌊z j / (3 : ℝ) ^ (l₁ + 1) + 1 / 2⌋
  let z' : Vec d := (3 : ℝ) ^ ((l₁ + 2) - 1) • fun j ↦ (p j : ℝ)
  let I := Finset.Icc (l₁ + 2) l₀
  let n := (I.filter fun i ↦ ε < F i).card
  let X := badScaleCount ν σbar T R ω l₀ c₀ Z ϑ (fun _ ↦ ε)
  have he : l₁ + 2 - 1 = l₁ + 1 := by omega
  have hz' : z' ∈ Z := by simpa only [z', p, he] using hz
  have hc : ∀ i ∈ I, pathError ν σbar T R ω z' i c₀ = pathError ν σbar T R ω z i c₀ := by
    intro i hi
    have hg : pathCentre T i z' = pathCentre T i z := by
      simpa only [z', p, he] using pathCentre_eq_round_of_marked T hmarked (Finset.mem_Icc.1 hi).1 z
    unfold pathError
    rw [hg]
  have hcard : (n : ℝ) ≤ ((I.filter fun i ↦ ε < pathError ν σbar T R ω z' i c₀).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (show I.filter (fun i ↦ ε < F i) ⊆
        I.filter (fun i ↦ ε < pathError ν σbar T R ω z' i c₀) from fun i hi ↦ by
      obtain ⟨hiI, hbad⟩ := Finset.mem_filter.1 hi
      exact Finset.mem_filter.2 ⟨hiI, (hbad.trans_le (hF i hiI)).trans_eq (hc i hiI).symm⟩)
  have hX := Prelim.card_pathError_gt_le_badScaleCount ν σbar T R ω ϑ (fun _ ↦ ε) hscale p hz' hfin
  change _ ≤ ϑ * ((l₀ : ℝ) - (l₁ + 2 : ℤ) + 1) + X.toReal at hX
  have hn := hcard.trans hX
  change (n : ℝ) ≤ 2 * X.toReal
  by_cases hn₀ : n = 0
  · rw [hn₀, Nat.cast_zero]
    exact mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn₀
  linarith only [hn, hn₁, hsmall]

end AnomalousScaling.Root
