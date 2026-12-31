module

public import AnomalousScaling.Prelim.HomogDet.Besov
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Local estimates for Lemma 8.3: from the squared Besov bound to the Besov bound

`exproj_besov` bounds `3^{-ℓ/2} w X²` for a Besov seminorm `X` in `[0, ∞]`; this file extracts the bound
`X ≤ 3^{ℓ/4} √(C/w)` in the reals.
-/

public section

open Homogenization AnomalousScaling
open scoped ENNReal

namespace IntermittentField

/-- A bound `3^{-ℓ/2} w X² ≤ C` gives `X < ∞` and `X ≤ 3^{ℓ/4} √(C/w)`. -/
theorem exrepl_loc_besov_real {X : ℝ≥0∞} {w C : ℝ} (ℓ : ℤ) (hw : 0 < w) (hC : 0 ≤ C)
    (h : ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 2 : ℝ) * ℓ)) * (ENNReal.ofReal w * X ^ 2) ≤
      ENNReal.ofReal C) :
    X ≠ ⊤ ∧ X.toReal ≤ (3 : ℝ) ^ ((1 / 4 : ℝ) * ℓ) * √(C / w) := by
  have h3 : 0 < (3 : ℝ) ^ (-(1 / 2 : ℝ) * ℓ) := Real.rpow_pos_of_pos (by norm_num) _
  have hfin : X ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.top_pow two_ne_zero, ENNReal.mul_top (ENNReal.ofReal_pos.2 hw).ne',
      ENNReal.mul_top (ENNReal.ofReal_pos.2 h3).ne'] at h
    exact ENNReal.ofReal_ne_top (top_le_iff.1 h)
  refine ⟨hfin, ?_⟩
  set r : ℝ := (3 : ℝ) ^ ((1 / 4 : ℝ) * ℓ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hX0 : 0 ≤ X.toReal := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_pow hX0, ← ENNReal.ofReal_mul hw.le,
    ← ENNReal.ofReal_mul h3.le, ENNReal.ofReal_le_ofReal_iff hC] at h
  have hscale : (3 : ℝ) ^ (-(1 / 2 : ℝ) * ℓ) = (r ^ 2)⁻¹ := by
    rw [hr, show -(1 / 2 : ℝ) * ℓ = -(((1 / 4 : ℝ) * ℓ) * 2) by ring,
      Real.rpow_neg (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_two]
  rw [hscale] at h
  have h' : w * X.toReal ^ 2 ≤ r ^ 2 * C := (inv_mul_le_iff₀ (by positivity)).1 h
  refine (sq_le_sq₀ hX0 (by positivity)).1 ?_
  rw [mul_pow, Real.sq_sqrt (div_nonneg hC hw.le), ← mul_div_assoc, le_div_iff₀ hw]
  linarith

/-- One depth term is bounded by the full negative Besov seminorm of the pull-back. -/
theorem exrepl_loc_term_le_besov {d : ℕ} (s : ℝ) (ℓ : ℤ) (G : Vec d → Vec d) (n : ℕ) :
    ENNReal.ofReal ((3 : ℝ) ^ (s * ℓ) *
      cubeBesovNegativeVectorDepthSeminorm (originCube d ℓ) s G n) ≤ besovNegSeminorm s 1 0 ℓ G := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ofReal_partial_le_besovNegSeminorm s ℓ G n)
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
  unfold cubeBesovNegativeVectorPartialSeminormTwo
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f := fun k ↦ cubeBesovNegativeVectorDepthSeminorm (originCube d ℓ) s G k ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_self n))

end IntermittentField
