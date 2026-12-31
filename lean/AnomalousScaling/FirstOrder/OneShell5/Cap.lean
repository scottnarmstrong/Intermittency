module

public import AnomalousScaling.FirstOrder.OneShellA.Sign
public import AnomalousScaling.FirstOrder.Defs.Quantities
import AnomalousScaling.FirstOrder.OneShellA.Pathwise
import Algsuperdiff.Section3.Provider.Stream.OriginConcentration

/-!
# The exceptional-event cap for the coarse slope

The operator-norm form of (e.fo.cap) at the full cutoff, using the entrywise
cap from the proof of Proposition 3.16(a).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02 (matrixOperatorNorm matrixOperatorNorm_nonneg)

namespace AnomalousScaling.FirstOrder

/-- The coarse slope is bounded by the exponential cap times the two error terms
of AZ 13:408–413. -/
theorem fo_oneShell_cap (d : ℕ) [NeZero d] (hd : 2 ≤ d) (j : ℕ) :
    ∃ E₀ : ℝ, 0 ≤ E₀ ∧ ∀ {s : ℝ}, 0 < s → s ≤ 1 / 2 → ∀ (M : ABKModel d) (h : ℕ), 1 ≤ h →
      ∀ (n L' L m : ℤ), m - L' = (j + 1 : ℤ) * h →
        ∀ (hs' : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (σ : ℝ), 0 < σ →
          ∀ᵐ ω ∂M.P.toMeasure,
            matrixOperatorNorm (coarseSlope M hs' i ω) ≤ Real.exp (E₀ * h) *
              ((1 + foError (s / 8) σ (latticePt n 0) m (coeffField M.nu m ω).toFun) ^ 2 +
                (1 + foError (s / 8) σ (latticePt n i.1.1) L (coeffField M.nu L ω).toFun) ^ 2 *
                  (1 + matrixOperatorNorm (osaT M i m ω))) := by
  obtain ⟨C, hC, HC⟩ := osa_cap_sample d hd (s := 1 / 2) (by norm_num) le_rfl
  let A : ℝ := d * d * C
  let B : ℝ := (1 + (d : ℝ) / 2) * ((j : ℝ) + 1) * Real.log 3
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨Real.log (max 1 A) + B,
    add_nonneg (Real.log_nonneg (le_max_left _ _)) hB, ?_⟩
  intro s hs hs₂ M h hh n L' L m hm hs' i σ hσ
  filter_upwards [osaG_top_ae M hs' i] with ω hω
  let Φ : ℝ :=
    (1 + foError (s / 8) σ (latticePt n 0) m (coeffField M.nu m ω).toFun) ^ 2 +
      (1 + foError (s / 8) σ (latticePt n i.1.1) L (coeffField M.nu L ω).toFun) ^ 2 *
        (1 + matrixOperatorNorm (osaT M i m ω))
  have hΦ : 0 ≤ Φ := add_nonneg (sq_nonneg _)
    (mul_nonneg (sq_nonneg _) (add_nonneg zero_le_one (matrixOperatorNorm_nonneg _)))
  have hm' : (m : ℝ) - L' = ((j : ℝ) + 1) * h := by exact_mod_cast hm
  have hexp : (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((m : ℝ) - L')) = Real.exp (B * h) := by
    rw [Real.rpow_def_of_pos (by norm_num), hm']
    congr 1
    dsimp only [B]
    ring
  have hA : A ≤ Real.exp (Real.log (max 1 A) * h) := by
    have hlog := Real.log_nonneg (le_max_left (1 : ℝ) A)
    have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
    calc
      A ≤ max 1 A := le_max_right _ _
      _ = Real.exp (Real.log (max 1 A)) := (Real.exp_log (lt_of_lt_of_le zero_lt_one
        (le_max_left _ _))).symm
      _ ≤ _ := Real.exp_le_exp.mpr (le_mul_of_one_le_right hlog hh')
  rw [← hω]
  change matrixOperatorNorm (osaG M hs' i m ω) ≤ _ * Φ
  refine (Algsuperdiff.Section3.Provider.Stream.matrixOperatorNorm_le_sum_univ_abs_entry _).trans ?_
  calc
    _ ≤ ∑ _ : Fin d × Fin d, C * Real.exp (B * h) * Φ := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      refine (HC M n L' L m hs' i σ hσ m ω p.1 p.2).trans ?_
      rw [hexp, min_eq_left hs'.2.2]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le (Real.exp_nonneg _))
      have ht : 0 < s / 8 := div_pos hs (by norm_num)
      have ht₂ : s / 8 ≤ (1 / 2 : ℝ) / 8 := div_le_div_of_nonneg_right hs₂ (by norm_num)
      dsimp only [Φ]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_
        (add_nonneg zero_le_one (matrixOperatorNorm_nonneg _)))
      all_goals
        exact pow_le_pow_left₀ (add_nonneg zero_le_one
          (foError_nonneg (by norm_num : (0 : ℝ) < (1 / 2) / 8) ..))
          (add_le_add_right (foError_antitone ht ht₂ ..) _) 2
    _ = (A * Real.exp (B * h)) * Φ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul, A]
      ring
    _ ≤ _ := by
      rw [add_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hA (Real.exp_nonneg _)) hΦ

end AnomalousScaling.FirstOrder
