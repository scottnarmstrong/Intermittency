module

public import AnomalousScaling.Weighted.Defs.ShellSums
public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import AnomalousScaling.Prelim.Defs.Weighted
import AnomalousScaling.LocalStability.Est.Shell

/-!
# Derivative budget for the shells above a cube

The deterministic estimate in Lemma 8.2(a), before the Gaussian tail
is applied to the weighted sum of shell derivative norms.
-/

public section

open MeasureTheory Homogenization
open AnomalousScaling AnomalousScaling.TwoLevel
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

/-- The order-one and order-two derivative norms of the band are bounded
by the sums of the corresponding shell norms on the observation set. -/
theorem exproj_skewSize_shellBand_le {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {i m : ℤ} (him : i ≤ m) {U : Set (Vec d)} (hU : MeasurableSet U)
    (hUb : Bornology.IsBounded U) (hconv : Convex ℝ U) (ω : ℤ → ShellField d) :
    skewSize σ i U (shellBand ω i m) ≤ ENNReal.ofReal
      (σ⁻¹ * ∑ k ∈ Finset.Ioc i m,
        ((3 : ℝ) ^ i * sSup ((fun x ↦ matrixDerivativeNorm (ShellField.deriv (ω k) x)) '' U) +
         (3 : ℝ) ^ (2 * i) * sSup ((fun x ↦ matrixSecondDerivativeNorm (ShellField.secondDeriv (ω k) x)) '' U))) := by
  let I := Finset.Ioc i m
  let K := shellBand ω i m
  let A (k : ℤ) := sSup ((fun x ↦ matrixDerivativeNorm (ShellField.deriv (ω k) x)) '' U)
  let B (k : ℤ) := sSup ((fun x ↦ matrixSecondDerivativeNorm (ShellField.secondDeriv (ω k) x)) '' U)
  have ha k : 0 ≤ A k :=
    Real.sSup_nonneg fun _ ⟨_, _, he⟩ ↦ he ▸ matrixDerivativeNorm_nonneg _
  have hb k : 0 ≤ B k :=
    Real.sSup_nonneg fun _ ⟨_, _, he⟩ ↦ he ▸ matrixSecondDerivativeNorm_nonneg _
  obtain ⟨J, hJI, hK⟩ : ∃ J ⊆ I, K = fun x ↦ ∑ k ∈ J, ω k x := by
    rcases shellBand_eq_sum ω him with ⟨_, h⟩ | h
    · exact ⟨I, subset_rfl, funext h⟩
    · exact ⟨∅, Finset.empty_subset _, funext fun x ↦ (h x).trans Finset.sum_empty.symm⟩
  have hd := (LocalStability.locEst_isSkewW2Infty_sum ω J hconv hUb).2
  have hA : essSup (fun x ↦ ENNReal.ofReal
      (Algsuperdiff.Frozen.Section24.matrixDerivativeNorm (fderiv ℝ K x))) (volume.restrict U) ≤
      ENNReal.ofReal (∑ k ∈ I, A k) := by
    refine essSup_le_of_ae_le _ ((ae_restrict_mem hU).mono fun x hx ↦ ?_)
    rw [hK]
    refine ENNReal.ofReal_le_ofReal ((hd x).1.trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hJI fun k _ _ ↦ ha k)))
    exact le_csSup ((hUb.isCompact_closure.bddAbove_image
      (matrixDerivativeNorm_continuous.comp (ω k).deriv.continuous).continuousOn).mono
      (Set.image_mono subset_closure)) (Set.mem_image_of_mem _ hx)
  have hB : essSup (fun x ↦ ENNReal.ofReal
      (Algsuperdiff.Frozen.Section24.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ K) x)))
      (volume.restrict U) ≤ ENNReal.ofReal (∑ k ∈ I, B k) := by
    refine essSup_le_of_ae_le _ ((ae_restrict_mem hU).mono fun x hx ↦ ?_)
    rw [hK]
    refine ENNReal.ofReal_le_ofReal ((hd x).2.trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hJI fun k _ _ ↦ hb k)))
    exact le_csSup ((hUb.isCompact_closure.bddAbove_image
      (matrixSecondDerivativeNorm_continuous.comp (ω k).secondDeriv.continuous).continuousOn).mono
      (Set.image_mono subset_closure)) (Set.mem_image_of_mem _ hx)
  change skewSize σ i U K ≤ ENNReal.ofReal
    (σ⁻¹ * ∑ k ∈ I, ((3 : ℝ) ^ i * A k + (3 : ℝ) ^ (2 * i) * B k))
  unfold skewSize
  refine (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hA) (mul_le_mul' le_rfl hB))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (zpow_nonneg three_pos.le _), ← ENNReal.ofReal_mul (zpow_nonneg three_pos.le _),
    ← ENNReal.ofReal_add (mul_nonneg (zpow_nonneg three_pos.le _) (Finset.sum_nonneg fun k _ ↦ ha k))
      (mul_nonneg (zpow_nonneg three_pos.le _) (Finset.sum_nonneg fun k _ ↦ hb k)), ← ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le),
    Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

end IntermittentField
