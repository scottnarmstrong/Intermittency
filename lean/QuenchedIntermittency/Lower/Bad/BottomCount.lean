module

public import QuenchedIntermittency.Lower.Cells.Good
import QuenchedIntermittency.Lower.Cells.Index
import AnomalousScaling.Prelim.Count.Count
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Genealogy.Descent.Startup

/-! # The failure tail for the bottom count test

The bottom count (B3) and its union bound over the far cells in Step 3
of Theorem 3.1 (`05-lower.tex:32`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace QuenchedIntermittency

/-- The probability that (B3) fails is at most the single-count tail of
AZ Lemma 5.4(b) multiplied by `243^d`, the total number of candidate far cells. -/
theorem qilowB_bottom_count {d : ℕ} [NeZero d] (hd : 2 ≤ d) {cstar ε₀ : ℝ}
    (hcstar : 0 < cstar) (hε₀ : ε₀ ∈ Set.Ioc 0 (1 / 2)) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ δcnt ∈ Set.Icc (C * γ) 1, ∀ h CX : ℝ, 0 < CX →
      ∀ (l : ℤ) (zQ uJ : Fin d → ℤ),
        M.P.toMeasure {ω | ¬ LowBottomThree M ω ε₀ δcnt h CX l zQ uJ} ≤
          ENNReal.ofReal ((243 : ℝ) ^ d * C * (3 : ℝ) ^ d *
            Real.exp (-(|Real.log γ| / (8 * CX)) / (C * γ))) := by
  obtain ⟨C, γ₀, hC, hγ₀, H⟩ := pre_count d hd cstar ε₀ hcstar hε₀
  refine ⟨C, γ₀, hC, hγ₀, fun γ M hM hR hγ δcnt hδcnt h CX hCX l zQ uJ ↦ ?_⟩
  let S := lowCellsOf (l - 5) l zQ
  have hsub : lowFarIndex l zQ uJ ⊆ S := fun _ hz ↦ hz.1
  have hfin := lowCellsOf_finite (show l - 5 ≤ l by omega) zQ
  let E (u : Fin d → ℤ) := {ω | ENNReal.ofReal (|Real.log γ| / (8 * CX)) < lowCount M ω ε₀ δcnt h l u}
  let Q : ℝ := C * (3 : ℝ) ^ d * Real.exp (-(|Real.log γ| / (8 * CX)) / (C * γ))
  have hE (u : Fin d → ℤ) : M.P.toMeasure (E u) ≤ ENNReal.ofReal Q := by
    have hz : {x : Vec d | ∀ i, |x i - latticePt (l - 5) u i| < 2 / 3 * (3 : ℝ) ^ (l - 2)} ⊆
        cube (latticePt (l - 5) u) (l - 1) := by
      intro x hx
      refine gndesc_mem_cube_iff.2 fun i ↦ (hx i).trans_le ?_
      rw [show l - 1 = l - 2 + 1 by omega, zpow_add₀ three_ne_zero, zpow_one]
      linarith only [zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (l - 2)]
    have hcut := (H γ M hM hR hγ ∅ 1 (one_mem (Matrix.orthogonalGroup (Fin d) ℝ))).2
      (l - 2) (l - 1) (l + 2) (by omega) (by omega) _ _ hz δcnt hδcnt
      (Prelim.regularityThreshold ∅ (l - 2) h ε₀)
      (by intros; simp [Prelim.regularityThreshold])
    simpa only [E, Q, lowCount, show l - 1 - (l - 2) = 1 by omega, mul_one, zpow_natCast] using
      hcut.1 (|Real.log γ| / (8 * CX)) (by positivity)
  have hc : S.ncard = 243 ^ d := by
    dsimp [S]
    rw [lowCellsOf_ncard (by omega : l - 5 ≤ l), TwoLevel.ncard_cellIndex_eq_pow (by omega : l - 5 ≤ l),
      show (l - (l - 5)).toNat = 5 by omega, mul_comm, pow_mul]
    rfl
  calc
    _ ≤ M.P.toMeasure (⋃ u ∈ hfin.toFinset, E u) := measure_mono fun ω hω ↦ by
      change ¬ LowBottomThree M ω ε₀ δcnt h CX l zQ uJ at hω
      simp only [LowBottomThree, not_forall, not_le, exists_prop] at hω
      obtain ⟨u, hu, he⟩ := hω
      exact Set.mem_iUnion₂.2 ⟨u, hfin.mem_toFinset.2 (hsub hu), by simpa only [E, Set.mem_ofPred_eq, hM.1] using he⟩
    _ ≤ ∑ u ∈ hfin.toFinset, M.P.toMeasure (E u) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _u ∈ hfin.toFinset, ENNReal.ofReal Q := Finset.sum_le_sum fun u _ ↦ hE u
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin, hc]
      push_cast
      rw [← ENNReal.ofReal_ofNat (n := 243), ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 243), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [Q]
      ring

end QuenchedIntermittency
