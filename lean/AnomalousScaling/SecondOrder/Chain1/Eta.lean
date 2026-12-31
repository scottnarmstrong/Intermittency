module

public import AnomalousScaling.SecondOrder.Chain1.Weight
import AnomalousScaling.SecondOrder.Chain1.Average
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.SecondOrder.Slopes.Measurable
import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Proof.Recurrence.Sampling
import AnomalousScaling.Weighted.Basic.Means

/-!
# Weighted (p)-moment of the chain observation

The first sentence of AZ `sections/11-second-order.tex:209`. The weight is common to each
window at the observation scale, and independent of the shells defining its cell matrices.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

variable {d : ℕ} [NeZero d]

/-- Haar stationarity and shell independence for the (p)-moment of `η` in Step 1 (for every `p ≥ 1`). -/
theorem so_eta_weighted_p_of_one_le (M : ABKModel d) (hd : 2 ≤ d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 256) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M)
    {n k m : ℤ} (hk : n + 2 ≤ k) (hkm : k ≤ m)
    (e e' : Vec d) (he : vecNorm e = 1) (he' : vecNorm e' = 1) {p : ℝ} (hp : 1 ≤ p)
    (X : cellIndex d n (m - 2) → (ℤ → ShellField d) → ℝ)
    (hX₀ : ∀ y ω, 0 ≤ X y ω) (hXm : ∀ y, Measurable[sigmaIoc M k m] (X y))
    (hXc : ∀ y z : cellIndex d n (m - 2), soCentre n k y.1 = soCentre n k z.1 → X y = X z)
    {C : ℝ≥0∞}
    (hX : ∀ y, (∫⁻ ω, ENNReal.ofReal (X y ω) ^ p ∂completedLaw M) ≤ C) :
    (∫⁻ ω, ENNReal.ofReal (cellAvg _ (fun y : cellIndex d n (m - 2) ↦
      X y ω ^ p * vecNorm (soEta M hk e' y.1 ω) ^ p)) ∂completedLaw M) ≤
      C * structureFunction M n e e' p k := by
  let hs : n + 2 ≤ k ∧ k ≤ k ∧ k ≤ m := ⟨hk, le_rfl, hkm⟩
  let g (ω : ℤ → ShellField d) (y : cellIndex d n (m - 2)) :=
    X y ω ^ p * vecNorm (soEta M hk e' y.1 ω) ^ p
  let f (ω : ℤ → ShellField d) (i : pairIndex d n k k m) (y : pairCells d n k i.1) :=
    g ω (Proof.pairCellEquiv hs ⟨i, y⟩)
  change (∫⁻ ω, ENNReal.ofReal (cellAvg _ (g ω)) ∂completedLaw M) ≤ _
  simp_rw [← Proof.pairCellAvg_reindex hs]
  have hp₀ : 0 ≤ p := by linarith only [hp]
  refine @so_lintegral_pair_le _ (completedSigma M) (completedLaw M) _ _ _ _ _ f (fun i y ↦ ?_) (fun ω i y ↦ ?_) _ (fun i ↦ ?_)
  · let z := Proof.pairCellEquiv hs ⟨i, y⟩
    have hX' : Measurable[completedSigma M] (X z) :=
      (hXm z).mono (completion_le_completedSigma M (shellsSigma_le_pi (Set.Ioc k m))) le_rfl
    have hη := (so_eta_norm_measurable M hk e' z.1).mono (sigmaLE_le_completedSigma M k _) le_rfl
    have hv (ω : ℤ → ShellField d) : (ENNReal.ofReal (vecNorm (soEta M hk e' z.1 ω))).toReal =
        vecNorm (soEta M hk e' z.1 ω) := ENNReal.toReal_ofReal (vecNorm_nonneg _)
    exact (hX'.aemeasurable.pow_const p).mul
      (((hη.ennreal_toReal.aemeasurable).congr (ae_of_all _ hv)).pow_const p)
  · exact mul_nonneg (Real.rpow_nonneg (hX₀ _ ω) _) (Real.rpow_nonneg (vecNorm_nonneg _) _)
  · let y₀ : pairCells d n k i.1 := ⟨i.1.2, by
      change i.1.2 - i.1.2 ∈ cellIndex d n (k - 2)
      rw [sub_self]
      exact Proof.recurrence_zero_mem_cellIndex d n _⟩
    let z := Proof.pairCellEquiv hs ⟨i, y₀⟩
    have hdvd (j : Fin d) : (3 : ℤ) ^ (k - 2 - n).toNat ∣ i.1.2 j := by
      have h := dvd_add (i.2.2.1 j) (i.2.1.1 j)
      rwa [Pi.sub_apply, sub_add_cancel] at h
    have hz : ∀ (y : pairCells d n k i.1), X (Proof.pairCellEquiv hs ⟨i, y⟩) = X z := by
      intro y
      apply hXc
      simp only [z, Proof.pairCellEquiv_apply_val]
      rw [soCentre_eq hk hdvd y.2, soCentre_eq hk hdvd y₀.2]
    let F ω := ENNReal.ofReal (windowCellMatrixMoment M.nu_pos hk i.1.2 e' p ω)
    have hF : Measurable[sigmaLE M k Set.univ] F := so_measurable_cellMoment M hk i.1.2 e' hp₀
    have hFm : AEMeasurable F M.P.toMeasure :=
      NullMeasurable.aemeasurable (hF.mono (sigmaLE_le_completedSigma M k _) le_rfl)
    have hX' : Measurable[sigmaIoc M k m] (fun ω ↦ ENNReal.ofReal (X z ω) ^ p) :=
      ((hXm z).ennreal_ofReal).pow_const _
    have hf' (ω : ℤ → ShellField d) : ENNReal.ofReal (cellAvg _ (f ω i)) =
        ENNReal.ofReal (X z ω) ^ p * F ω := by
      simp only [f, g, hz, Proof.pairCellEquiv_apply_val]
      rw [so_cellAvg_mul]
      have hc : cellAvg (pairCells d n k i.1) (fun y ↦ vecNorm (soEta M hk e' y.1 ω) ^ p) =
          windowCellMatrixMoment M.nu_pos hk i.1.2 e' p ω :=
        so_eta_window_average M hk i.1.2 hdvd e' p ω
      rw [hc,
        ENNReal.ofReal_mul (Real.rpow_nonneg (hX₀ z ω) _),
        ← ENNReal.ofReal_rpow_of_nonneg (hX₀ z ω) hp₀]
    simp only [hf']
    rw [so_lintegral_shell_product M hX' hF, so_lintegral_completedLaw M hFm,
      lintegral_windowCellMatrixMoment_of_pos hd hcstar hγ M hM hrot hk i.1.2 he he'
        (zero_lt_one.trans_le hp)]
    exact mul_le_mul' (hX z) le_rfl

/-- Haar stationarity and shell independence for the (p)-moment of `η` in Step 1. -/
theorem so_eta_weighted_p (M : ABKModel d) (hd : 2 ≤ d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 256) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M)
    {n k m : ℤ} (hk : n + 2 ≤ k) (hkm : k ≤ m)
    (e e' : Vec d) (he : vecNorm e = 1) (he' : vecNorm e' = 1) {p : ℝ} (hp : 2 ≤ p)
    (X : cellIndex d n (m - 2) → (ℤ → ShellField d) → ℝ)
    (hX₀ : ∀ y ω, 0 ≤ X y ω) (hXm : ∀ y, Measurable[sigmaIoc M k m] (X y))
    (hXc : ∀ y z : cellIndex d n (m - 2), soCentre n k y.1 = soCentre n k z.1 → X y = X z)
    {C : ℝ≥0∞}
    (hX : ∀ y, (∫⁻ ω, ENNReal.ofReal (X y ω) ^ p ∂completedLaw M) ≤ C) :
    (∫⁻ ω, ENNReal.ofReal (cellAvg _ (fun y : cellIndex d n (m - 2) ↦
      X y ω ^ p * vecNorm (soEta M hk e' y.1 ω) ^ p)) ∂completedLaw M) ≤
      C * structureFunction M n e e' p k :=
  so_eta_weighted_p_of_one_le M hd hγ hcstar hM hrot hk hkm e e' he he' (one_le_two.trans hp) X hX₀ hXm hXc hX

end AnomalousScaling.SecondOrder
