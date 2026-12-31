module

public import AZCondensed.Maximal.Basic.TruncatedGrid
import AZCondensed.Prelim.Misc.Threshold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The uniform Gaussian grid tail in localized regularity. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section3
open scoped ENNReal

namespace AZCondensed.Local

/-- Equation (5.4). The truncated grid sum has a Gaussian tail with a constant fixed before the
auxiliary parameter `a`. For thresholds above the length of the grid sum, the exceptional event is
empty. -/
theorem exists_truncatedGridSum_tail (d : ℕ) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ a₀ C γ₀ : ℝ, 0 < a₀ ∧ 0 < C ∧ 0 < γ₀ ∧
      ∀ a : ℝ, a₀ ≤ a →
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → 0 < γ → γ ≤ γ₀ →
      ∀ (z : Vec d) (K i : ℤ), i ≤ K - 2 → ∀ t : ℝ, 0 ≤ t →
        let E := {ω | ENNReal.ofReal (a * Real.sqrt γ * ((K : ℝ) - i + t)) <
          Maximal.truncatedGridSum M z i K ω}
        (Cutoff.cutoffSampleLaw M).toMeasure E ≤ ENNReal.ofReal
          (C * Real.exp (-(a ^ 2 * ((K : ℝ) - i + t) ^ 2 / (C * ((K : ℝ) - i))))) ∧
        (1 / 2 < a * Real.sqrt γ / 2 * (1 + t / ((K : ℝ) - i)) → E = ∅) := by
  obtain ⟨a₀, B, γ₀, ha₀, hB, hγ₀, hgrid⟩ :=
    Maximal.exists_truncatedGridSum_le_threshold d hcstar
  let c : ℝ := (1 / 16) ^ (9 : ℕ) * cstar ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  let C := max B (8 * B / c)
  have hC : 0 < C := hB.trans_le (le_max_left _ _)
  refine ⟨a₀, C, γ₀, ha₀, hC, hγ₀, ?_⟩
  intro a ha γ M hM hγ hsmall z K i hi t ht E
  let n : ℝ := (K : ℝ) - i
  have hn : 2 ≤ n := by
    dsimp [n]
    exact_mod_cast (show 2 ≤ K - i by omega)
  have hn0 : 0 < n := by linarith only [hn]
  have ha0 : 0 < a := ha₀.trans_le ha
  let t' := a / a₀ * (n + t) - n
  have ht' : 0 ≤ t' := by
    have h := le_mul_of_one_le_left (show 0 ≤ n + t by positivity)
      ((one_le_div ha₀).2 ha)
    dsimp [t']
    linarith only [h, ht]
  have heq : a₀ * (n + t') = a * (n + t) := by
    dsimp [t']
    field_simp
    ring
  have heq' : a₀ * Real.sqrt γ * (n + t') = a * Real.sqrt γ * (n + t) := by
    rw [mul_right_comm a₀, heq, mul_right_comm a]
  let θ := a * Real.sqrt γ / 2 * (1 + t / n)
  have hθ : θ = a₀ * Real.sqrt γ / 2 * (1 + t' / n) := by
    dsimp [θ]
    calc
      _ = a * Real.sqrt γ * (n + t) / (2 * n) := by field_simp
      _ = a₀ * Real.sqrt γ * (n + t') / (2 * n) := by rw [heq']
      _ = _ := by field_simp
  have hE : E = {ω | ENNReal.ofReal (a₀ * Real.sqrt γ * (n + t')) <
      Maximal.truncatedGridSum M z i K ω} := by
    dsimp only [E, n] at *
    rw [heq']
  obtain ⟨hgood, hlarge⟩ := hgrid γ M hM hγ hsmall z K
  by_cases hθhi : θ ≤ 1 / 2
  · have hθlo : a₀ * Real.sqrt γ / 2 ≤ θ := by
      rw [hθ]
      exact le_mul_of_one_le_right (by positivity) (by linarith only [div_nonneg ht' hn0.le])
    obtain ⟨Z, _, htail, hbound⟩ := hgood θ hθlo hθhi
    refine ⟨?_, fun h ↦ False.elim (not_lt_of_ge hθhi h)⟩
    have hsub : E ⊆ {ω | (((K - i - 1).toNat : ℕ) : ℕ∞) < Z ω} := by
      rw [hE]
      intro ω hω
      exact lt_of_not_ge (fun h ↦ not_lt_of_ge
        (hbound i hi t' ht' hθ ω h) hω)
    have hnat : (((K - i).toNat : ℕ) : ℝ) = n := by
      dsimp [n]
      exact_mod_cast (Int.toNat_of_nonneg (show 0 ≤ K - i by omega))
    have hquad : (n - 1) * c * θ ^ 2 / (B * γ) ≥
        a ^ 2 * (n + t) ^ 2 / (C * n) := by
      have hθeq : θ = a * Real.sqrt γ * (n + t) / (2 * n) := by
        dsimp [θ]
        field_simp
      rw [hθeq, div_pow, mul_pow, mul_pow, Real.sq_sqrt hγ.le]
      have hCB : 8 * B ≤ C * c := (div_le_iff₀ hc).1 (le_max_right B (8 * B / c))
      have h1 : 4 * B * n ≤ (n - 1) * (C * c) := by
        calc
          _ ≤ (8 * B) * (n - 1) := by nlinarith only [hn, hB]
          _ ≤ (C * c) * (n - 1) := mul_le_mul_of_nonneg_right hCB (by linarith only [hn])
          _ = _ := by ring
      field_simp
      nlinarith only [h1]
    calc
      _ ≤ (Cutoff.cutoffSampleLaw M).toMeasure
          {ω | (((K - i - 1).toNat : ℕ) : ℕ∞) < Z ω} := measure_mono hsub
      _ = _ := by rw [Misc.threshold_tail_eq Z K i hi]
      _ ≤ _ := htail (K - i).toNat
      _ ≤ _ := by
        rw [hnat]
        rw [show (n - 1) * (1 / 16) ^ (9 : ℕ) * cstar ^ (2 : ℕ) * θ ^ (2 : ℕ) =
          (n - 1) * c * θ ^ 2 by dsimp [c]; ring]
        apply ENNReal.ofReal_le_ofReal
        refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) hC.le
        rw [neg_div]
        exact neg_le_neg hquad
  · have he : E = ∅ := by
      rw [hE]
      exact Set.eq_empty_iff_forall_notMem.2 fun ω hω ↦
        not_lt_of_ge (hlarge i hi t' ht' (hθ ▸ lt_of_not_ge hθhi) ω) hω
    exact ⟨by rw [he, measure_empty]; exact bot_le, fun _ ↦ he⟩

end AZCondensed.Local
