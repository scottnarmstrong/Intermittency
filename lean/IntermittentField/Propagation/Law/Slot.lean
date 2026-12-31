module

public import IntermittentField.Propagation.Law.Lint
public import IntermittentField.Propagation.Law.Marg
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.meanFactor
import IntermittentField.Common.DesignTuple
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Frozen.neZero_of_model

/-! # A functional of one slot of the design law

For `W ≥ 0` on matrices, `∫⁻ W(U_j) d(designLaw) ≤ K ∫⁻ ⨍_y W(b⁻¹ 𝔹_{□_s, Q_y}) dP`, the mean over the cells
`y` of scale `n_j` of `□_{s-2}` (the marginal bound `pglaw_marginal`). -/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.Proof
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d r : ℕ}

/-- **The marginal bound for the law of the tuples**, for a functional of the `j`-th entry. -/
theorem pglaw_lintegral_slot (M : ABKModel d) (D : Design d r) {K : ℝ} (hK : D.HasMarginalConstant K)
    (s : ℤ) (hs : D.ambient + 2 ≤ s) (j : Fin r) {W : Mat d → ℝ} (hW : Measurable W)
    (hW0 : ∀ B, 0 ≤ W B) :
    haveI := neZero_of_model M
    ∫⁻ U, ENNReal.ofReal (W (U j)) ∂designLaw M D s hs ≤ ENNReal.ofReal K *
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (D.slot j) (s - 2)) fun y ↦
        W ((meanFactor M s)⁻¹ • cubeMatrix M.nu_pos s 0 (cube (latticePt (D.slot j) y) (D.slot j)) ω))
        ∂M.P.toMeasure := by
  have := neZero_of_model M
  have hK0 : 0 ≤ K := by linarith [hK.1]
  rw [pglaw_lintegral_designLaw M D s hs (G := fun U ↦ ENNReal.ofReal (W (U j)))
    (ENNReal.measurable_ofReal.comp (hW.comp (measurable_pi_apply j)))]
  have hc0 : 0 < Nat.card (cellIndex d D.ambient (s - 2)) :=
    haveI := (finite_cellIndex d D.ambient (s - 2)).to_subtype
    Nat.card_pos_iff.2 ⟨⟨⟨0, recurrence_zero_mem_cellIndex d _ _⟩⟩, inferInstance⟩
  have hinv : ((Nat.card (cellIndex d D.ambient (s - 2)) : ℝ≥0∞))⁻¹ =
      ENNReal.ofReal ((Nat.card (cellIndex d D.ambient (s - 2)) : ℝ))⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hc0), ENNReal.ofReal_natCast]
  have hmeas (x : cellIndex d D.ambient (s - 2)) (T : (j : Fin r) → cellIndex d (D.slot j) D.ambient) :
      Measurable fun ω ↦ ENNReal.ofReal (W ((meanFactor M s)⁻¹ • cubeMatrix M.nu_pos s 0
        (cube (latticePt D.ambient (x : Fin d → ℤ) + latticePt (D.slot j) (T j : Fin d → ℤ))
          (D.slot j)) ω)) :=
    ENNReal.measurable_ofReal.comp (hW.comp ((measurable_pi_apply j).comp
      (measurable_designTuple M D s hs x T)))
  have hswap : ((Nat.card (cellIndex d D.ambient (s - 2)) : ℝ≥0∞))⁻¹ * ∑ x : cellIndex d D.ambient (s - 2),
      ∑ T : (j : Fin r) → cellIndex d (D.slot j) D.ambient, D.law T *
      ∫⁻ ω, ENNReal.ofReal (W ((meanFactor M s)⁻¹ • cubeMatrix M.nu_pos s 0
        (cube (latticePt D.ambient (x : Fin d → ℤ) + latticePt (D.slot j) (T j : Fin d → ℤ))
          (D.slot j)) ω)) ∂M.P.toMeasure = ∫⁻ ω, ((Nat.card (cellIndex d D.ambient (s - 2)) : ℝ≥0∞))⁻¹ *
        ∑ x : cellIndex d D.ambient (s - 2),
          ∑ T : (j : Fin r) → cellIndex d (D.slot j) D.ambient, D.law T * ENNReal.ofReal (W ((meanFactor M s)⁻¹ • cubeMatrix M.nu_pos s 0
          (cube (latticePt D.ambient (x : Fin d → ℤ) + latticePt (D.slot j) (T j : Fin d → ℤ))
            (D.slot j)) ω)) ∂M.P.toMeasure := by
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (by exact_mod_cast hc0.ne')),
      lintegral_finsetSum Finset.univ fun x _ ↦ Finset.measurable_sum _ fun T _ ↦ (hmeas x T).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [lintegral_finsetSum Finset.univ fun T _ ↦ (hmeas x T).const_mul _]
    exact Finset.sum_congr rfl fun T _ ↦ (lintegral_const_mul' _ _ (D.law.apply_ne_top T)).symm
  have hpt (ω : ℤ → ShellField d) : ((Nat.card (cellIndex d D.ambient (s - 2)) : ℝ≥0∞))⁻¹ *
      ∑ x : cellIndex d D.ambient (s - 2),
        ∑ T : (j : Fin r) → cellIndex d (D.slot j) D.ambient, D.law T * ENNReal.ofReal
          (W ((meanFactor M s)⁻¹ • cubeMatrix M.nu_pos s 0
            (cube (latticePt D.ambient (x : Fin d → ℤ) + latticePt (D.slot j) (T j : Fin d → ℤ))
              (D.slot j)) ω)) ≤ ENNReal.ofReal K * ENNReal.ofReal
        (cellAvg (cellIndex d (D.slot j) (s - 2)) fun y ↦ W ((meanFactor M s)⁻¹ •
          cubeMatrix M.nu_pos s 0 (cube (latticePt (D.slot j) y) (D.slot j)) ω)) := by
    have h1 := pglaw_marginal D hK j hs (fun y ↦ W ((meanFactor M s)⁻¹ • cubeMatrix M.nu_pos s 0
      (cube (latticePt (D.slot j) y) (D.slot j)) ω)) fun y ↦ hW0 _
    have heq (x : cellIndex d D.ambient (s - 2))
        (T : (j : Fin r) → cellIndex d (D.slot j) D.ambient) :
        W ((meanFactor M s)⁻¹ • cubeMatrix M.nu_pos s 0 (cube (latticePt D.ambient (x : Fin d → ℤ) +
          latticePt (D.slot j) (T j : Fin d → ℤ)) (D.slot j)) ω) =
        W ((meanFactor M s)⁻¹ • cubeMatrix M.nu_pos s 0 (cube (latticePt (D.slot j)
          ((pglawCellEquiv D j hs (x, T j) : cellIndex d (D.slot j) (s - 2)) : Fin d → ℤ))
          (D.slot j)) ω) := by
      have := pglawCellEquiv_latticePt D j hs (x, T j)
      simp only at this
      rw [this]
    simp only [heq]
    rw [← ENNReal.ofReal_mul hK0, hinv]
    refine le_of_eq_of_le ?_ (ENNReal.ofReal_le_ofReal h1)
    rw [ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      Finset.sum_nonneg fun T _ ↦ mul_nonneg ENNReal.toReal_nonneg (hW0 _)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun T _ ↦ mul_nonneg ENNReal.toReal_nonneg (hW0 _)]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (D.law.apply_ne_top T)]
  beta_reduce
  rw [hswap]
  exact (lintegral_mono hpt).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)

end IntermittentField
