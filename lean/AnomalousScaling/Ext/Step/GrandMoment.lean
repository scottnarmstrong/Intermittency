module

public import AnomalousScaling.SecondOrder.Second.Main
public import AnomalousScaling.SecondOrder.Chain1.Weight
import AnomalousScaling.SecondOrder.Chain1.Average
import AnomalousScaling.SecondOrder.Slopes.Measurable
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.Weighted.Basic.Means
import AnomalousScaling.Proof.Recurrence.Matrix
import AnomalousScaling.Proof.Recurrence.Cells

/-! # The grandchild moment and its lagged update

The grandchild's cell moment is lower-shell measurable. Factoring its
upper-shell weight gives the base bound for the localized Taylor estimate.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.SecondOrder AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.Step

variable {d : ℕ} [NeZero d] {n L' L m : ℤ}

/-- The grandchild observable integrated over the fine cells of a pair. -/
theorem step_grand_cellAvg (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (e' : Vec d) (p : ℝ) (ω : ℤ → ShellField d) :
    cellAvg (pairCells d n L' i.1) (fun y ↦ vecNorm (obsGrand M hs e' y ω) ^ p) =
      windowCellMatrixMoment M.nu_pos hs.1 i.1.2 e' p ω := by
  simp only [← so_block_eta M hs e']
  have hz (t : Fin d) : (3 : ℤ) ^ (L' - 2 - n).toNat ∣ i.1.2 t := by
    have H := (pow_dvd_pow (3 : ℤ) (show (L' - 2 - n).toNat ≤ (L - 2 - n).toNat by
      have := hs.2.1
      omega)).trans (i.2.1.1 t)
    simpa only [Pi.sub_apply, sub_add_cancel] using dvd_add (i.2.2.1 t) H
  exact so_eta_window_average M hs.1 i.1.2 hz e' p ω

/-- A higher-shell weight on the grandchild factors out of its cell moment.
Use the weight one for the original grandchild moment. -/
theorem step_grand_weighted_moment (M : ABKModel d) (hd : 2 ≤ d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 256) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
    {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1) {p : ℝ} (hp : 0 < p)
    {X : (ℤ → ShellField d) → ℝ} (hX : Measurable[sigmaIoc M L' m] X) (hX₀ : ∀ ω, 0 ≤ X ω) :
    (∫⁻ ω, ENNReal.ofReal (cellAvg (pairCells d n L' i.1) fun y ↦
      X ω ^ p * vecNorm (obsGrand M hs e' y ω) ^ p) ∂completedLaw M) =
      (∫⁻ ω, ENNReal.ofReal (X ω) ^ p ∂completedLaw M) * structureFunction M n e e' p L' := by
  simp_rw [so_cellAvg_mul, step_grand_cellAvg M hs i e' p,
    ENNReal.ofReal_mul (Real.rpow_nonneg (hX₀ _) _),
    ← ENNReal.ofReal_rpow_of_nonneg (hX₀ _) hp.le]
  let Q (ω : ℤ → ShellField d) := ENNReal.ofReal (windowCellMatrixMoment M.nu_pos hs.1 i.1.2 e' p ω)
  have hQm : Measurable[sigmaLE M L' Set.univ] Q := so_measurable_cellMoment M hs.1 i.1.2 e' hp.le
  rw [so_lintegral_shell_product M (hX.ennreal_ofReal.pow_const p) hQm,
    so_lintegral_completedLaw M
      (NullMeasurable.aemeasurable (hQm.mono (sigmaLE_le_completedSigma M L' Set.univ) le_rfl)),
    lintegral_windowCellMatrixMoment_of_pos hd hcstar hγ M hM hrot hs.1 i.1.2 he he' hp]

/-- The order-`p` moment of the lagged image of the grandchild is bounded by
the exponential upper-shell weight appearing at the top of the chain. -/
theorem step_lagged_base_moment (M : ABKModel d) (hd : 2 ≤ d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 256) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
    {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1) {p : ℝ} (hp : 0 < p)
    (hm : Measurable[sigmaIoc M L' m] fun ω ↦ ENNReal.ofReal (soUpsilon M hs i 0 0 ω))
    {C : ℝ≥0∞}
    (hC : ∫⁻ ω, ENNReal.ofReal (soUpsilon M hs i 0 0 ω) ^ p ∂completedLaw M ≤ C) :
    ∫⁻ ω, ENNReal.ofReal (cellAvg (pairCells d n L' i.1) fun y ↦
      vecNorm (matVecMul (matTranspose (laggedFactor M hs i ω)) (obsGrand M hs e' y ω)) ^ p)
      ∂completedLaw M ≤ C * structureFunction M n e e' p L' := by
  let X := soUpsilon M hs i 0 0
  have hX₀ (ω : ℤ → ShellField d) : 0 ≤ X ω := by
    simp only [X, soUpsilon, lt_irrefl, ite_false, Real.exp_nonneg]
  have hXm : Measurable[sigmaIoc M L' m] X :=
    by
    have H := hm.ennreal_toReal
    change Measurable[sigmaIoc M L' m] (fun ω ↦ (ENNReal.ofReal (X ω)).toReal) at H
    simpa only [ENNReal.toReal_ofReal (hX₀ _)] using H
  have hpoint (ω : ℤ → ShellField d) :
      cellAvg (pairCells d n L' i.1) (fun y ↦
        vecNorm (matVecMul (matTranspose (laggedFactor M hs i ω)) (obsGrand M hs e' y ω)) ^ p) ≤
      cellAvg (pairCells d n L' i.1) (fun y ↦ X ω ^ p * vecNorm (obsGrand M hs e' y ω) ^ p) := by
    classical
    let : Fintype (pairCells d n L' i.1) := @Fintype.ofFinite _ (Proof.finite_pairCells i.1)
    simp only [cellAvg, finsum_eq_sum_of_fintype]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ ?_) (Nat.cast_nonneg _)
    rw [← Real.mul_rpow (hX₀ ω) (vecNorm_nonneg _)]
    refine Real.rpow_le_rpow (vecNorm_nonneg _) ?_ hp.le
    have h := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm
      (matTranspose (laggedFactor M hs i ω)) (obsGrand M hs e' y ω)
    rw [Proof.matrixOperatorNorm_matTranspose] at h
    refine h.trans (mul_le_mul_of_nonneg_right ((Proof.matrixOperatorNorm_le_exp_sub_one _).trans ?_)
      (vecNorm_nonneg _))
    simp only [X, soUpsilon, lt_irrefl, ite_false, Real.exp_le_exp]
    have h₁ := matrixOperatorNorm_nonneg (laggedFactor M hs i ω - 1)
    have h₂ := matrixOperatorNorm_nonneg (blockFresh M hs i ω)
    linarith only [h₁, h₂]
  refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hpoint ω)).trans ?_
  rw [step_grand_weighted_moment M hd hγ hcstar hM hrot hs i he he' hp hXm hX₀]
  exact mul_le_mul_left hC _

end AnomalousScaling.Step
