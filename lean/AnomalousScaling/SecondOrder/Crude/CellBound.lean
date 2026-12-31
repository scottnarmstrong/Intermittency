module

public import AnomalousScaling.SecondOrder.Crude.Chain
public import AnomalousScaling.TwoLevel.Defs.Admissible
public import AnomalousScaling.TwoLevel.Defs.Solutions
public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.SecondOrder.Crude.Window
import AnomalousScaling.SecondOrder.Window.Moments
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic

/-! # Pointwise cell moment of a two-level remainder

The comparison on the child window controls the cell average before any
conditional expectation is taken (*The multifractal structure*, §6.1, Step 1).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.TwoLevel AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

/-- The order-`p` moment over the cells of the child is bounded by the normalized size and
its maximal observable, simultaneously for arbitrary further environment weights. -/
theorem so_window_remainder_cell_bound {d : ℕ} [NeZero d] (M : ABKModel d)
    {n k₀ k l : ℤ} (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l) (i : pairIndex d n k₀ k l)
    (Cδ : ℝ) (Y : (ℤ → ShellField d) → ℝ≥0∞) {e' : Vec d} (he' : vecNorm e' = 1)
    {p : ℝ} (hp : 1 ≤ p)
    (hsize : ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
      normalizedSize (sigmaBar M) Cδ k (cube (latticePt n i.1.1) k) (twoW M hs i ω ξ)
        (twoG M n k l i.1.1 ω ξ) ≤ Y ω * ENNReal.ofReal (vecNorm ξ)) :
    ∀ᵐ ω ∂M.P.toMeasure,
      ENNReal.ofReal ((∑ᶠ z ∈ cellIndex d n (k - 2),
        vecNorm (soRem M (hs.1.trans hs.2.1) hs.2.2 e' (i.1.1 + z) ω) ^ p) /
        (cellIndex d n (k - 2)).ncard) ≤
      (d : ℝ≥0∞) ^ (3 * p) *
        (Y ω ^ p * maximalObservable (sigmaBar M) Cδ n e' p (childWindow hs i)
          (coeffField M.nu k ω)) := by
  obtain ⟨φ, g, a, hadm, hsz, hv, ha⟩ := so_window_pair M hs i Cδ Y e'
  filter_upwards [hsize] with ω hω
  let V := childWindow hs i
  have hn : n + 2 ≤ V.scale := hs.1.trans hs.2.1
  have hrot : (V.rot : Mat d) = 1 := rfl
  have hEll := coeffField_isUniformlyElliptic M.nu_pos V.scale ω
    (rotCube_isDomain V.rot.2 V.centre V.scale).2.1
  have h := window_cell_bound hn hrot hEll hp he' (φ ω) (g ω) (hadm ω) (hsz ω) _ (hv ω)
  rw [ha ω hω] at h
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hscl (v : Vec d) : vecNorm ((d : ℝ)⁻¹ • v) = (d : ℝ)⁻¹ * vecNorm v := by
    rw [vecNorm, vecNorm, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd0.le)]
  simp only [hscl, Real.mul_rpow (inv_nonneg.mpr hd0.le) (vecNorm_nonneg _)] at h
  have hf := finite_cellIndex_window (d := d) (show n ≤ k - 2 by have := hs.1.trans hs.2.1; omega)
  change ENNReal.ofReal ((∑ᶠ z ∈ cellIndex d n (k - 2),
    (↑d : ℝ)⁻¹ ^ p * vecNorm (soRem M (hs.1.trans hs.2.1) hs.2.2 e' (i.1.1 + z) ω) ^ p) /
      (cellIndex d n (k - 2)).ncard) ≤ _ at h
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, ← Finset.mul_sum, mul_div_assoc,
    ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hd0.le) _),
    ← finsum_mem_eq_finite_toFinset_sum _ hf] at h
  have hdE : (d : ℝ≥0∞) ^ p * ENNReal.ofReal ((d : ℝ)⁻¹ ^ p) = 1 := by
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg hd0.le (zero_le_one.trans hp),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hd0.le _),
      ← Real.mul_rpow hd0.le (inv_nonneg.mpr hd0.le), mul_inv_cancel₀ hd0.ne',
      Real.one_rpow, ENNReal.ofReal_one]
  have h' := mul_le_mul_right h ((d : ℝ≥0∞) ^ p)
  rw [← mul_assoc, hdE, one_mul, ← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _
    (zero_le_one.trans hp) (by positivity), show p + 2 * p = 3 * p by ring] at h'
  exact h'

end AnomalousScaling.SecondOrder
