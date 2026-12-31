module

public import AnomalousScaling.FirstOrder.Defs.Lattice
public import AnomalousScaling.Frozen.Defs.cellIndex
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import AnomalousScaling.Prelim.CountGeo.Paths

/-!
# An enclosing lattice for the Step 5 errors

All the centres of the lattice cubes in either domain lie in the same grid
inside the top cube. This grid can be used both for the sum of scale maxima
and for testing failure of the good event.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- A common enclosing grid for the two good-event tests in Steps 3 and 4.
The sum of scale maxima is bounded by the number of scales times the
grid maximum. Failure of the good event forces that maximum above the
good-event threshold. -/
theorem oneShell_grid_controls_errors {d : ℕ} [NeZero d] {ι : Type*}
    {L' m : ℤ} {s σ δ : ℝ} (hδ : 0 ≤ δ)
    {x : ι → Vec d} {mV : ι → ℤ} {η : ι → CoeffField d}
    (hm : ∀ i, mV i ≤ m) (hV : ∀ i, cube (x i) (mV i) ⊆ cube (0 : Vec d) m) :
    let Y := ⨆ j : ι × (Finset.Icc L' m) × cellIndex d (L' - 2) m,
      ENNReal.ofReal (foError (s / 8) σ (latticePt (L' - 2) j.2.2.1) j.2.1.1 (η j.1))
    ENNReal.ofReal (foSigma s σ L' m x mV η) ≤ (Finset.Icc L' m).card * Y ∧
      (¬ IsFoGood s σ L' δ x mV η → ENNReal.ofReal δ < Y) := by
  intro Y
  have hpt (i : ι) (y : Vec d) (l : ℤ) (hy : IsFoLatticeCube L' (x i) (mV i) y l) :
      ENNReal.ofReal (foError (s / 8) σ y l (η i)) ≤ Y := by
    obtain ⟨hl, hmV, ⟨z, rfl⟩, hsub⟩ := hy
    have hc : latticePt (L' - 2) z ∈ cube (latticePt (L' - 2) z) l := by
      rw [mem_cube_iff_norm_sub_lt, sub_self, norm_zero]
      exact div_pos (zpow_pos three_pos _) two_pos
    have hz : z ∈ cellIndex d (L' - 2) m := by
      have h := hV i (hsub hc)
      rw [latticePt] at h
      exact (AnomalousScaling.TwoLevel.two_window_grid_centre_mem_iff (z := (0 : Vec d))).1
        (by simpa only [zero_add] using h)
    exact le_iSup_of_le
      (i, ⟨l, Finset.mem_Icc.2 ⟨hl, hmV.trans (hm i)⟩⟩, ⟨z, hz⟩) le_rfl
  constructor
  · by_cases hY : Y = ⊤
    · by_cases hsc : (Finset.Icc L' m).card = 0
      · simp only [foSigma, Finset.card_eq_zero.1 hsc, Finset.sum_empty, ENNReal.ofReal_zero, zero_le]
      · rw [hY, ENNReal.mul_top (by exact_mod_cast hsc)]
        exact le_top
    have hmax (l : ℤ) : foScaleMax s σ L' x mV η l ≤ Y.toReal := by
      refine Real.iSup_le ?_ ENNReal.toReal_nonneg
      intro q
      exact (ENNReal.ofReal_le_iff_le_toReal hY).1 (hpt q.1.1 q.1.2 l q.2)
    have hsum : foSigma s σ L' m x mV η ≤ ((Finset.Icc L' m).card : ℝ) * Y.toReal := by
      unfold foSigma
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        (Finset.sum_le_sum (s := Finset.Icc L' m) fun l _ ↦ hmax l)
    refine (ENNReal.ofReal_le_ofReal hsum).trans_eq ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hY]
  · classical
    intro h
    simp only [IsFoGood, not_forall, not_le, exists_prop] at h
    obtain ⟨i, y, l, hy, hlt⟩ := h
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ |>.2 hlt).trans_le (hpt i y l hy)

end AnomalousScaling.FirstOrder
