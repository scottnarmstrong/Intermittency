module

public import AnomalousScaling.Frozen.Defs.obsGrand
public import AnomalousScaling.Frozen.Defs.obsRemV
public import AnomalousScaling.Frozen.Defs.obsRemW
public import AnomalousScaling.Frozen.Defs.remainderV
public import AnomalousScaling.Frozen.Defs.remainderW
public import AnomalousScaling.Frozen.Defs.laggedFactor
public import AnomalousScaling.Frozen.Defs.coarseSlope
public import AnomalousScaling.Frozen.Defs.matInner
public import AnomalousScaling.Frozen.Defs.pairCellAvg
import IntermittentField.Block.Remainders.Columns
import IntermittentField.Block.Remainders.Measurable
import AnomalousScaling.Proof.Recurrence.MajorantS

/-! # From coordinate directions to Frobenius norms

Step 2 of the proof of Theorem 4.3 (`sections/03-block.tex:72`): AZ's second-order bounds in the direction
`e' = e_α` add up over `α` to bounds on the Frobenius norms of the remainders, since `|A|_F² = Σ_α |Aᵗ e_α|²`.
The integrand of AZ's first bound at `p = q = 2` has the weight `e^{4|P_i − I|} ≥ 1` and `|η|^0 = 1`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} {n L' L m : ℤ}

/-- Summing AZ's directional bounds over the coordinate vectors `e' = e_α` bounds the Frobenius norms
of the remainders: the first display is `Σ_α` of AZ's first bound at `p = q = 2`, the second of its
second bound. -/
theorem bkrem_sum_bounds (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    {Y Y' : Fin d → ℝ≥0∞}
    (h1 : ∀ α : Fin d, ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦
        Real.exp (2 * 2 * matrixOperatorNorm (laggedFactor M hs i ω - 1)) *
          vecNorm (obsGrand M hs (Pi.single α 1) y ω) ^ ((2 : ℝ) - 2) *
          (vecNorm (obsRemV M hs (Pi.single α 1) y ω) +
            matrixOperatorNorm (coarseSlope M hs i ω) *
              vecNorm (obsGrand M hs (Pi.single α 1) y ω)) ^ (2 : ℝ)) ∂M.P.toMeasure ≤ Y α)
    (h2 : ∀ α : Fin d, ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun _ y ↦
        vecNorm (obsRemW M hs (Pi.single α 1) y ω) ^ (2 : ℝ)) ∂M.P.toMeasure ≤ Y' α) :
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦
        matInner (remainderV M hs y ω) (remainderV M hs y ω) +
          matInner (grandCell M hs y ω * coarseSlope M hs i ω)
            (grandCell M hs y ω * coarseSlope M hs i ω)) ∂M.P.toMeasure ≤ ∑ α, Y α) ∧
    ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun _ y ↦
        matInner (remainderW M hs y ω) (remainderW M hs y ω)) ∂M.P.toMeasure ≤ ∑ α, Y' α := by
  classical
  have hnn {f : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → ℝ} (hf : ∀ i y, 0 ≤ f i y) :
      0 ≤ pairCellAvg f := by
    have h0 : pairCellAvg (fun (_ : pairIndex d n L' L m) (_ : pairCells d n L' _) ↦ (0 : ℝ)) = 0 := by
      simpa using Proof.recurrence_pairCellAvg_const_mul (n := n) (L' := L') (L := L) (m := m) 0
        (fun _ _ ↦ (0 : ℝ))
    exact h0 ▸ Proof.recurrence_pairCellAvg_mono hf
  constructor
  · -- the squared columns `|(R^v)ᵗ e_α|² + |(Q Σ)ᵗ e_α|²`
    set g : Fin d → (ℤ → ShellField d) → ℝ := fun α ω ↦ pairCellAvg fun i y ↦
      vecNorm (obsRemV M hs (Pi.single α 1) y ω) ^ 2 +
        vecNorm (matVecMul (matTranspose (grandCell M hs y ω * coarseSlope M hs i ω))
          (Pi.single α 1)) ^ 2 with hg
    have hsum (ω : ℤ → ShellField d) : (pairCellAvg fun i y ↦
        matInner (remainderV M hs y ω) (remainderV M hs y ω) +
          matInner (grandCell M hs y ω * coarseSlope M hs i ω)
            (grandCell M hs y ω * coarseSlope M hs i ω)) = ∑ α, g α ω := by
      rw [hg, ← bkrem_pairCellAvg_sum]
      congr 1
      funext i y
      simp only [bkrem_matInner_self_eq_sum, ← Finset.sum_add_distrib]
      rfl
    have hgm (α : Fin d) : Measurable (g α) := by
      refine bkrem_measurable_pairCellAvg fun i y ↦ ?_
      exact (bkrem_measurable_sq (bkrem_measurable_remainderV M hs i y) α).add
        (bkrem_measurable_sq (bkrem_measurable_grandSlope M hs i y) α)
    have hg0 (α : Fin d) (ω : ℤ → ShellField d) : 0 ≤ g α ω :=
      hnn fun i y ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
    calc _ = ∫⁻ ω, ∑ α, ENNReal.ofReal (g α ω) ∂M.P.toMeasure := by
          refine lintegral_congr fun ω ↦ ?_
          rw [hsum, ENNReal.ofReal_sum_of_nonneg fun α _ ↦ hg0 α ω]
      _ = ∑ α, ∫⁻ ω, ENNReal.ofReal (g α ω) ∂M.P.toMeasure :=
          lintegral_finsetSum _ fun α _ ↦ (hgm α).ennreal_ofReal
      _ ≤ ∑ α, Y α := Finset.sum_le_sum fun α _ ↦ le_trans (lintegral_mono fun ω ↦ ?_) (h1 α)
    refine ENNReal.ofReal_le_ofReal (Proof.recurrence_pairCellAvg_mono fun i y ↦ ?_)
    have hη := vecNorm_nonneg (obsGrand M hs (Pi.single α 1) y ω)
    have hv := vecNorm_nonneg (obsRemV M hs (Pi.single α 1) y ω)
    have hS := bkrem_vecNorm_transpose_mul_le (grandCell M hs y ω) (coarseSlope M hs i ω)
      (Pi.single α 1)
    have hS0 := vecNorm_nonneg (matVecMul (matTranspose (grandCell M hs y ω *
      coarseSlope M hs i ω)) (Pi.single α 1))
    have hop := matrixOperatorNorm_nonneg (coarseSlope M hs i ω)
    have hexp : 1 ≤ Real.exp (2 * 2 * matrixOperatorNorm (laggedFactor M hs i ω - 1)) :=
      Real.one_le_exp (by have := matrixOperatorNorm_nonneg (laggedFactor M hs i ω - 1); positivity)
    have hS' : vecNorm (matVecMul (matTranspose (grandCell M hs y ω * coarseSlope M hs i ω))
        (Pi.single α 1)) ≤ matrixOperatorNorm (coarseSlope M hs i ω) *
          vecNorm (obsGrand M hs (Pi.single α 1) y ω) := hS
    rw [sub_self, Real.rpow_zero, mul_one, Real.rpow_two]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hexp)
    nlinarith [mul_le_mul hS' hS' hS0 (mul_nonneg hop hη), mul_nonneg hv (mul_nonneg hop hη)]
  · have hgm (α : Fin d) : Measurable fun ω ↦ pairCellAvg fun _ y ↦
        vecNorm (obsRemW M hs (Pi.single α 1) y ω) ^ (2 : ℝ) := by
      refine bkrem_measurable_pairCellAvg fun i y ↦ ?_
      simp only [Real.rpow_two]
      exact bkrem_measurable_sq (bkrem_measurable_remainderW M hs i y) α
    have hg0 (α : Fin d) (ω : ℤ → ShellField d) : 0 ≤ pairCellAvg fun (_ : pairIndex d n L' L m) (y : pairCells d n L' _) ↦
        vecNorm (obsRemW M hs (Pi.single α 1) y ω) ^ (2 : ℝ) :=
      hnn fun i y ↦ Real.rpow_nonneg (vecNorm_nonneg _) _
    calc _ = ∫⁻ ω, ∑ α, ENNReal.ofReal (pairCellAvg fun (i : pairIndex d n L' L m) y ↦
          vecNorm (obsRemW M hs (Pi.single α 1) y ω) ^ (2 : ℝ)) ∂M.P.toMeasure := by
          refine lintegral_congr fun ω ↦ ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun α _ ↦ hg0 α ω, ← bkrem_pairCellAvg_sum]
          congr 2
          funext i y
          simp only [Real.rpow_two, bkrem_matInner_self_eq_sum, obsRemW]
      _ = ∑ α, ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun (i : pairIndex d n L' L m) y ↦
          vecNorm (obsRemW M hs (Pi.single α 1) y ω) ^ (2 : ℝ)) ∂M.P.toMeasure :=
          lintegral_finsetSum _ fun α _ ↦ (hgm α).ennreal_ofReal
      _ ≤ ∑ α, Y' α := Finset.sum_le_sum fun α _ ↦ h2 α

end IntermittentField
