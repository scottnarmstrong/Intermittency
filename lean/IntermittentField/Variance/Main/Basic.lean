module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.matInner
import IntermittentField.Block.Decoupling.Bounds
import Mathlib.Algebra.Order.Chebyshev

/-! # Elementary estimates for the variance bound (Corollary 3.12(b))

A bounded test function that is Lipschitz for the operator norm is Lipschitz for the
Frobenius norm and continuous; the square of a cell average is at most the cell average of the squares.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open scoped Matrix.Norms.Frobenius

namespace IntermittentField

variable {d : ℕ}

/-- A test function Lipschitz for the operator norm is Lipschitz for the Frobenius norm. -/
theorem crvar2_sq_sub_le {ψ : Mat d → ℝ} {L : ℝ}
    (hL : ∀ A B, |ψ A - ψ B| ≤ L * matrixOperatorNorm (A - B)) (A B : Mat d) :
    (ψ A - ψ B) ^ 2 ≤ L ^ 2 * matInner (A - B) (A - B) := by
  have h1 : |ψ A - ψ B| ≤ |L| * Real.sqrt (matInner (A - B) (A - B)) := by
    refine (hL A B).trans ?_
    have h2 : matrixOperatorNorm (A - B) ≤ Real.sqrt (matInner (A - B) (A - B)) := by
      refine (dc_opNorm_le _).trans (le_of_eq ?_)
      rw [dc_matInner_self, Real.sqrt_sq (norm_nonneg _)]
    calc L * matrixOperatorNorm (A - B) ≤ |L| * matrixOperatorNorm (A - B) :=
          mul_le_mul_of_nonneg_right (le_abs_self L) (matrixOperatorNorm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (abs_nonneg L)
  calc (ψ A - ψ B) ^ 2 = |ψ A - ψ B| ^ 2 := (sq_abs _).symm
    _ ≤ (|L| * Real.sqrt (matInner (A - B) (A - B))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = L ^ 2 * matInner (A - B) (A - B) := by
      rw [mul_pow, sq_abs, Real.sq_sqrt (by rw [dc_matInner_self]; positivity)]

/-- The square of a cell average is at most the cell average of the squares. -/
theorem crvar2_cellAvg_sq_le {s : Set (Fin d → ℤ)} (hs : s.Finite) (f : s → ℝ) :
    cellAvg s f ^ 2 ≤ cellAvg s fun y ↦ f y ^ 2 := by
  have := hs.to_subtype
  have := Fintype.ofFinite s
  simp only [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  rcases Nat.eq_zero_or_pos (Fintype.card s) with h0 | hpos
  · simp [h0]
  have hc : (0 : ℝ) < Fintype.card s := by exact_mod_cast hpos
  rw [div_pow, div_le_div_iff₀ (by positivity) hc]
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset s)) (f := f)
  rw [Finset.card_univ] at this
  nlinarith [this, hc]

/-- The squared difference of two weighted cell averages of `ψ`, given a bound `c * g` cell by cell. -/
theorem crvar2_cellAvg_sq_sub_le_of {s : Set (Fin d → ℤ)} (hs : s.Finite) {w : (Fin d → ℤ) → ℝ}
    (hw : ∀ y, |w y| ≤ 1) {ψ : Mat d → ℝ} {X Y : s → Mat d} {c : ℝ} {g : s → ℝ}
    (h : ∀ y, (ψ (X y) - ψ (Y y)) ^ 2 ≤ c * g y) :
    (cellAvg s (fun y ↦ w y * ψ (X y)) - cellAvg s (fun y ↦ w y * ψ (Y y))) ^ 2 ≤
      c * cellAvg s g := by
  have := hs.to_subtype
  have := Fintype.ofFinite s
  have h1 := crvar2_cellAvg_sq_le hs (fun y ↦ w y * ψ (X y) - w y * ψ (Y y))
  have h2 : cellAvg s (fun y ↦ w y * ψ (X y)) - cellAvg s (fun y ↦ w y * ψ (Y y)) =
      cellAvg s (fun y ↦ w y * ψ (X y) - w y * ψ (Y y)) := by
    simp only [cellAvg, finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, sub_div]
  rw [h2]
  refine h1.trans ?_
  simp only [cellAvg, finsum_eq_sum_of_fintype]
  rw [← mul_div_assoc, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ ?_) (Nat.cast_nonneg _)
  have hw2 : w y ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hw _)
  calc (w y * ψ (X y) - w y * ψ (Y y)) ^ 2 = w y ^ 2 * (ψ (X y) - ψ (Y y)) ^ 2 := by ring
    _ ≤ 1 * (ψ (X y) - ψ (Y y)) ^ 2 := mul_le_mul_of_nonneg_right hw2 (sq_nonneg _)
    _ ≤ c * g y := by rw [one_mul]; exact h y

/-- The mean square of the difference of two weighted cell averages of `ψ`. -/
theorem crvar2_cellAvg_sq_sub_le {s : Set (Fin d → ℤ)} (hs : s.Finite) {w : (Fin d → ℤ) → ℝ}
    (hw : ∀ y, |w y| ≤ 1) {ψ : Mat d → ℝ} {L : ℝ}
    (hL : ∀ A B, |ψ A - ψ B| ≤ L * matrixOperatorNorm (A - B)) (X Y : s → Mat d) :
    (cellAvg s (fun y ↦ w y * ψ (X y)) - cellAvg s (fun y ↦ w y * ψ (Y y))) ^ 2 ≤
      L ^ 2 * cellAvg s fun y ↦ matInner (X y - Y y) (X y - Y y) :=
  crvar2_cellAvg_sq_sub_le_of hs hw fun y ↦ crvar2_sq_sub_le hL (X y) (Y y)

/-- A nonnegative a.e. strongly measurable `f` with `∫⁻ ofReal f ≤ ofReal c` has `∫ f ≤ c`. -/
theorem crvar2_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf0 : ∀ ω, 0 ≤ f ω) (hf : AEStronglyMeasurable f μ)
    (h : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal c) : ∫ ω, f ω ∂μ ≤ c := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hf0) hf]
  exact ENNReal.toReal_le_of_le_ofReal hc h

end IntermittentField
