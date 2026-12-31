module

public import AnomalousScaling.FirstOrder.OneShell12.ConditionalNorm
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.sigmaIoc
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.SecondOrder.Chain1.Geometry
import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.Proof.Recurrence.Matrix
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.SecondOrder.Chain1.Average
import AnomalousScaling.SecondOrder.Chain23.Slope
import AnomalousScaling.SecondOrder.Chain23.TermMeasurable
import AnomalousScaling.SecondOrder.Slopes.Sigma
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm

/-!
# The crude moments of the remainders of the chain

Hypothesis (ii) of AZ, Lemma 14.8, above the lowest scales (`sections/14-increments.tex:252-275`):
the remainder `R = D + Σᵗ v` of a step of the chain has moments bounded by those of the defect `D`
of the preceding step and of the slope `Σ` against `v`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.FirstOrder AnomalousScaling.SecondOrder
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

private theorem chainCrude_vec_le {p : ℝ} (hp : 1 ≤ p) (A : Mat d) (r v : Vec d) :
    vecNorm r ^ p ≤ (2 : ℝ) ^ (p - 1) * (vecNorm (r - matVecMul (matTranspose A) v) ^ p +
      matrixOperatorNorm A ^ p * vecNorm v ^ p) := by
  have h := TwoLevel.chain_vecNorm_add_le (r - matVecMul (matTranspose A) v)
    (matVecMul (matTranspose A) v)
  have hA := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (matTranspose A) v
  rw [Proof.matrixOperatorNorm_matTranspose] at hA
  rw [sub_add_cancel] at h
  refine (Real.rpow_le_rpow (vecNorm_nonneg _) (h.trans (add_le_add_right hA _))
    (zero_le_one.trans hp)).trans ?_
  rw [← Real.mul_rpow (matrixOperatorNorm_nonneg _) (vecNorm_nonneg _)]
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ⟨_, vecNorm_nonneg _⟩
    ⟨_, mul_nonneg (matrixOperatorNorm_nonneg A) (vecNorm_nonneg v)⟩ hp

/-- **The weighted moment of a remainder on one window**, from the moment of the defect
`R - Σᵗ v`, for vectors `v` of the shells up to `k₀`, the coarse slope `Σ` of the chain with its
majorant `Z`, and a weight `X` of the shells above `k₀`. -/
theorem chain_crude_window_le [NeZero d] (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M) {n k₀ k l m m' : ℤ}
    (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l) (i : pairIndex d n k₀ k m) {p A C : ℝ} (hγ : 0 < γ)
    (hp : 1 ≤ p) (hA : 1 ≤ A) (hC : 1 ≤ C) {X Z : (ℤ → ShellField d) → ℝ≥0∞}
    (hX : Measurable[sigmaIoc M k₀ m'] X)
    (hX2 : ∫⁻ ω, X ω ^ (2 * p) ∂completedLaw M ≤ ENNReal.ofReal A)
    {v R : (Fin d → ℤ) → (ℤ → ShellField d) → Vec d}
    (hv : ∀ y, Measurable[sigmaLE M k₀ Set.univ] (v y)) {P B : ℝ≥0∞}
    (hP : ∫⁻ ω, ENNReal.ofReal (cellAvg (pairCells d n k₀ i.1) fun y ↦ vecNorm (v y.1 ω) ^ p)
      ∂completedLaw M = P)
    (hZ : Measurable[sigmaLE M k₀ Set.univ] Z)
    (hZc : ∀ y : pairCells d n k₀ i.1, ∀ q : ℝ, 1 ≤ q → q ≤ p → ∀ᵐ ω ∂completedLaw M,
      @foCondNorm _ (completedSigma M) (sigmaLE M k₀ Set.univ) (completedLaw M) (4 * q)
        (fun η ↦ ENNReal.ofReal (matrixOperatorNorm (so_chain_slope M hs y.1 η))) ω ≤
          ENNReal.ofReal (C * Real.sqrt (q * γ)) * Z ω)
    (hZw : ∫⁻ ω, Z ω ^ (2 * p) * ENNReal.ofReal (cellAvg (pairCells d n k₀ i.1) fun y ↦
      vecNorm (v y.1 ω) ^ p) ∂completedLaw M ≤ ENNReal.ofReal (C ^ (2 * p)) * P)
    (hB : ∫⁻ ω, X ω ^ p * ENNReal.ofReal (cellAvg (pairCells d n k₀ i.1) fun y ↦
      vecNorm (R y.1 ω - matVecMul (matTranspose (so_chain_slope M hs y.1 ω)) (v y.1 ω)) ^ p)
        ∂completedLaw M ≤ B) :
    ∫⁻ ω, X ω ^ p * ENNReal.ofReal (cellAvg (pairCells d n k₀ i.1) fun y ↦
      vecNorm (R y.1 ω) ^ p) ∂completedLaw M ≤
      ENNReal.ofReal (2 ^ (p - 1)) *
        (B + ENNReal.ofReal ((A * C ^ 2 * Real.sqrt (p * γ)) ^ p) * P) := by
  classical
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  let : Fintype (pairCells d n k₀ i.1) := @Fintype.ofFinite _ (Proof.finite_pairCells i.1)
  let y₀ : pairCells d n k₀ i.1 := ⟨i.1.2, by
    change i.1.2 - i.1.2 ∈ cellIndex d n (k₀ - 2)
    rw [sub_self]
    exact Proof.recurrence_zero_mem_cellIndex d n _⟩
  have hc (y : pairCells d n k₀ i.1) : so_chain_slope M hs y.1 = so_chain_slope M hs y₀.1 := by
    have h := (so_chain_slope_window M hs i).2
    exact (h y).trans (h y₀).symm
  let S (ω : ℤ → ShellField d) := ENNReal.ofReal (matrixOperatorNorm (so_chain_slope M hs y₀.1 ω))
  let Q (ω : ℤ → ShellField d) := ENNReal.ofReal (cellAvg (pairCells d n k₀ i.1) fun y ↦
    vecNorm (v y.1 ω) ^ p)
  have hS : Measurable[completedSigma M] S := (so_chain_slope_factors_measurable M hM hrot hs y₀.1 0).1
  have hQ : Measurable[sigmaLE M k₀ Set.univ] Q := by
    let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M k₀ Set.univ
    simp only [Q, cellAvg, finsum_eq_sum_of_fintype, div_eq_mul_inv]
    exact ((Finset.univ.measurable_fun_sum fun (y : pairCells d n k₀ i.1) _ ↦
      (rootNear_continuous_vecNorm.measurable.comp (hv y.1)).pow_const p).mul_const _).ennreal_ofReal
  have hXm : Measurable[completedSigma M] X := hX.mono (completion_le_completedSigma M
    (iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le)) le_rfl
  have hp0 := zero_le_one.trans hp
  have h := so_weighted_slope_le M hγ hp hA hC (hX.pow_const p) (by
    simpa only [← ENNReal.rpow_mul, mul_comm p 2] using hX2) hQ hP hS hZ (hZc y₀) hZw hp le_rfl
  have hpt (ω : ℤ → ShellField d) : ENNReal.ofReal (cellAvg (pairCells d n k₀ i.1) fun y ↦
      vecNorm (R y.1 ω) ^ p) ≤ ENNReal.ofReal (2 ^ (p - 1)) *
        (ENNReal.ofReal (cellAvg (pairCells d n k₀ i.1) fun y ↦ vecNorm (R y.1 ω -
          matVecMul (matTranspose (so_chain_slope M hs y.1 ω)) (v y.1 ω)) ^ p) + S ω ^ p * Q ω) := by
    have hle : cellAvg (pairCells d n k₀ i.1) (fun y ↦ vecNorm (R y.1 ω) ^ p) ≤
        (2 : ℝ) ^ (p - 1) * (cellAvg (pairCells d n k₀ i.1) (fun y ↦ vecNorm (R y.1 ω -
          matVecMul (matTranspose (so_chain_slope M hs y.1 ω)) (v y.1 ω)) ^ p) +
            matrixOperatorNorm (so_chain_slope M hs y₀.1 ω) ^ p *
              cellAvg (pairCells d n k₀ i.1) fun y ↦ vecNorm (v y.1 ω) ^ p) := by
      rw [← so_cellAvg_mul]
      simp only [cellAvg, finsum_eq_sum_of_fintype]
      rw [← add_div, ← Finset.sum_add_distrib, ← mul_div_assoc, Finset.mul_sum]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ ?_) (Nat.cast_nonneg _)
      have h := chainCrude_vec_le hp (so_chain_slope M hs y.1 ω) (R y.1 ω) (v y.1 ω)
      rw [congrFun (hc y) ω] at h ⊢
      exact h
    refine (ENNReal.ofReal_le_ofReal hle).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_add_le.trans (add_le_add le_rfl (le_of_eq ?_)))
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (matrixOperatorNorm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (matrixOperatorNorm_nonneg _) hp0]
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (2 ^ (p - 1)) * (X ω ^ p * ENNReal.ofReal
          (cellAvg (pairCells d n k₀ i.1) fun y ↦ vecNorm (R y.1 ω -
            matVecMul (matTranspose (so_chain_slope M hs y.1 ω)) (v y.1 ω)) ^ p) +
          Q ω * (X ω ^ p * S ω ^ p)) ∂completedLaw M :=
        lintegral_mono fun ω ↦ (mul_le_mul' le_rfl (hpt ω)).trans_eq (by ring)
    _ = _ := by
        have hm : Measurable[completedSigma M] fun ω ↦ Q ω * (X ω ^ p * S ω ^ p) :=
          (hQ.mono (sigmaLE_le_completedSigma M _ _) le_rfl).mul
            ((hXm.pow_const p).mul (hS.pow_const p))
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ hm]
    _ ≤ _ := mul_le_mul' le_rfl (add_le_add hB h)

end AnomalousScaling
