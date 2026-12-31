module

public import AnomalousScaling.SecondOrder.Chain23.Pair
public import AnomalousScaling.SecondOrder.Chain23.Shells
import AnomalousScaling.SecondOrder.Chain1.Eta
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.SecondOrder.Crude.Origin
import AnomalousScaling.Proof.Recurrence.Cells
import Mathlib.Tactic.Linarith

/-!
# Endpoint moments on the chain cells

The order-zero observation moment and the bottom-level estimate in AZ
`sections/11-second-order.tex:135,183-185,229,239`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

variable {d : ℕ} [NeZero d]

/-- The order-zero input for the previous mixed moment (for every `p ≥ 1`). -/
theorem so_chain_eta_average_of_one_le (M : ABKModel d) (hd : 2 ≤ d) {γ cstar : ℝ}
    (hγ : γ ∈ Set.Ioc 0 (1 / 256)) (hcstar : cstar ∈ Set.Ioc 0 (3 / 2))
    (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M)
    {n k L' L m : ℤ} (hk : n + 2 ≤ k) (hkm : k ≤ m)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (e e' : Vec d) (he : vecNorm e = 1) (he' : vecNorm e' = 1)
    {p : ℝ} (hp : 1 ≤ p) :
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    let ν : Measure I := (Nat.card I : ℝ≥0∞)⁻¹ • Measure.count
    (∫⁻ i, (∫⁻ ω, ENNReal.ofReal (vecNorm (soEta M hk e' i.2.1 ω)) ^ p ∂completedLaw M) ∂ν) ≤
      structureFunction M n e e' p k := by
  intro I ν
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  let f (z : (ℤ → ShellField d) × I) := vecNorm (soEta M hk e' z.2.2.1 z.1) ^ p
  have hp₀ : 0 ≤ p := by linarith only [hp]
  have hn (z : (ℤ → ShellField d) × I) : 0 ≤ f z := Real.rpow_nonneg (vecNorm_nonneg _) _
  have hf (i : I) : AEMeasurable (fun ω ↦ f (ω, i)) (completedLaw M) := by
    have H := (so_eta_norm_measurable M hk e' i.2.1).mono (sigmaLE_le_completedSigma M k _) le_rfl
    have hη : AEMeasurable (fun ω ↦ vecNorm (soEta M hk e' i.2.1 ω)) (completedLaw M) :=
      H.ennreal_toReal.aemeasurable.congr (ae_of_all _ fun _ ↦ ENNReal.toReal_ofReal (vecNorm_nonneg _))
    exact hη.pow_const p
  have h := so_lintegral_pairCellAvg_sections hs hf hn
  change _ = ∫⁻ i, (∫⁻ ω, ENNReal.ofReal (f (ω, i)) ∂completedLaw M) ∂ν at h
  simp only [f, ← ENNReal.ofReal_rpow_of_nonneg (vecNorm_nonneg _) hp₀] at h
  rw [← h]
  have H := so_eta_weighted_p_of_one_le M hd hγ hcstar hM hrot hk hkm e e' he he' hp
    (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one) (fun _ ↦ measurable_const) (fun _ _ _ ↦ rfl)
    (C := 1) (fun _ ↦ by simp only [ENNReal.ofReal_one, ENNReal.one_rpow, lintegral_one, measure_univ, le_rfl])
  simp only [Real.one_rpow, one_mul] at H
  simp_rw [← Proof.pairCellAvg_reindex hs] at H
  simpa only [f, Proof.pairCellEquiv_apply_val] using H

/-- The order-zero input for the previous mixed moment. -/
theorem so_chain_eta_average_le (M : ABKModel d) (hd : 2 ≤ d) {γ cstar : ℝ}
    (hγ : γ ∈ Set.Ioc 0 (1 / 256)) (hcstar : cstar ∈ Set.Ioc 0 (3 / 2))
    (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M)
    {n k L' L m : ℤ} (hk : n + 2 ≤ k) (hkm : k ≤ m)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (e e' : Vec d) (he : vecNorm e = 1) (he' : vecNorm e' = 1)
    {p : ℝ} (hp : 2 ≤ p) :
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    let ν : Measure I := (Nat.card I : ℝ≥0∞)⁻¹ • Measure.count
    (∫⁻ i, (∫⁻ ω, ENNReal.ofReal (vecNorm (soEta M hk e' i.2.1 ω)) ^ p ∂completedLaw M) ∂ν) ≤
      structureFunction M n e e' p k :=
  so_chain_eta_average_of_one_le M hd hγ hcstar hM hrot hk hkm hs e e' he he' (one_le_two.trans hp)

/-- The exponential crude moment, if bounded on the paper's pair average, can be
used in the sectionwise integral under the completed law. -/
theorem so_chain_crude_average_le (M : ABKModel d) {n k l L' L m : ℤ}
    (hk : n + 2 ≤ k) (hkl : k ≤ l) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (e' : Vec d) {p : ℝ} (hp : 0 ≤ p) {B : ℝ≥0∞} :
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    let ν : Measure I := (Nat.card I : ℝ≥0∞)⁻¹ • Measure.count
    let f (ω : ℤ → ShellField d) (i : I) :=
      Real.exp (2 * p * matrixOperatorNorm (soFresh M hk hkl i.2.1 ω)) *
        vecNorm (soRem M hk hkl e' i.2.1 ω) ^ p
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg (fun i y ↦ f ω ⟨i, y⟩)) ∂M.P.toMeasure) ≤ B →
    (∫⁻ i, (∫⁻ ω,
      ENNReal.ofReal (Real.exp (2 * p * matrixOperatorNorm (soFresh M hk hkl i.2.1 ω))) *
        ENNReal.ofReal (vecNorm (soRem M hk hkl e' i.2.1 ω)) ^ p ∂completedLaw M) ∂ν) ≤ B := by
  intro I ν f hB
  have hf (i : I) : AEMeasurable (fun ω ↦ f ω i) M.P.toMeasure := so_aemeasurable_term M hk hkl e' i.2.1 p
  have hn (ω : ℤ → ShellField d) (i : I) : 0 ≤ f ω i :=
    mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (vecNorm_nonneg _) _)
  have he (ω : ℤ → ShellField d) (i : I) :
      ENNReal.ofReal (Real.exp (2 * p * matrixOperatorNorm (soFresh M hk hkl i.2.1 ω))) *
        ENNReal.ofReal (vecNorm (soRem M hk hkl e' i.2.1 ω)) ^ p = ENNReal.ofReal (f ω i) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (vecNorm_nonneg _) hp, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hEq (i : I) := so_lintegral_completedLaw M (hf i).ennreal_ofReal
  simp_rw [he, hEq]
  exact (le_of_eq (so_lintegral_pairCellAvg_sections hs (f := fun z ↦ f z.1 z.2)
    hf (fun z ↦ hn z.1 z.2)).symm).trans hB

end AnomalousScaling.SecondOrder
