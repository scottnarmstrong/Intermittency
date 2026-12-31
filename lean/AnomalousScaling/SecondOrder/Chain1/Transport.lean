module

public import AnomalousScaling.SecondOrder.Chain1.Defect
public import AnomalousScaling.SecondOrder.Chain1.Weight
import AnomalousScaling.SecondOrder.Slopes.Translate
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Root.Near.Radius

/-!
# Stationarity of the defect cell average

Translation carries a grandchild average in Step 1 to the corresponding two-level
configuration with parent at the origin. The weight is pulled back by the inverse translation.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- Stationarity of the weighted moment of one grandchild, for vectors `D` which are the vectors
`F` of the parent-centred configuration in the translated environment. -/
theorem so_lintegral_translate_of_vectors (M : ABKModel d) (hrot : IsRotationInvariant M)
    {n k₀ k l m : ℤ} (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l) (i : pairIndex d n k₀ k m)
    {D : (Fin d → ℤ) → (ℤ → ShellField d) → Vec d}
    {R : ∀ j : pairIndex d n k₀ k l, pairCells d n k₀ j.1 → (ℤ → ShellField d) → Vec d}
    (hD : ∀ y ω, D y ω = R (so_chain_pair n k₀ k l hs y) (so_chain_cell n k₀ k l hs y)
      (envPull 1 (latticePt n (soCentre n l y)) ω))
    (hR : ∀ j z, AEMeasurable (R j z) M.P.toMeasure)
    (p : ℝ) (X : (ℤ → ShellField d) → ℝ≥0∞) (hX : Measurable[completedSigma M] X) :
    let x := latticePt n (soCentre n l i.1.2)
    let j := so_chain_pair n k₀ k l hs i.1.2
    (∫⁻ ω, X ω ^ p * ENNReal.ofReal
      (cellAvg _ (fun y : pairCells d n k₀ i.1 ↦ vecNorm (D y.1 ω) ^ p)) ∂completedLaw M) =
    ∫⁻ ω, X (envPull 1 (-x) ω) ^ p * ENNReal.ofReal
      (cellAvg _ (fun y : pairCells d n k₀ j.1 ↦ vecNorm (R j y ω) ^ p)) ∂completedLaw M := by
  intro x j
  let v := soCentre n l i.1.2
  let y₀ : pairCells d n k₀ i.1 := ⟨i.1.2, by
    change i.1.2 - i.1.2 ∈ cellIndex d n (k₀ - 2)
    rw [sub_self]
    exact Proof.recurrence_zero_mem_cellIndex d n _⟩
  have hc := so_chain_grandchild_centres hs i y₀
  have hj : j.1.2 = i.1.2 - v := by
    change soCentre n k₀ i.1.2 - v = i.1.2 - v
    exact congrArg (· - v) hc.1
  let E : pairCells d n k₀ i.1 ≃ pairCells d n k₀ j.1 :=
    (Equiv.subRight v).subtypeEquiv fun z ↦ by
      change z - i.1.2 ∈ cellIndex d n (k₀ - 2) ↔ z - v - j.1.2 ∈ cellIndex d n (k₀ - 2)
      rw [hj, sub_sub_sub_cancel_right]
  let F (ω : ℤ → ShellField d) := ENNReal.ofReal
    (cellAvg _ (fun z : pairCells d n k₀ j.1 ↦ vecNorm (R j z ω) ^ p))
  have hpts (ω : ℤ → ShellField d) (y : pairCells d n k₀ i.1) :
      D y.1 ω = R j (E y) (envPull 1 x ω) := by
    have H := so_chain_grandchild_centres hs i y
    have hji : so_chain_pair n k₀ k l hs y.1 = j := by
      apply Subtype.ext
      change (soCentre n k y.1 - soCentre n l y.1, soCentre n k₀ y.1 - soCentre n l y.1) =
        (soCentre n k i.1.2 - v, soCentre n k₀ i.1.2 - v)
      rw [H.1, H.2.1, H.2.2, hc.1, hc.2.1]
    have key {j j' : pairIndex d n k₀ k l} (h : j = j')
        (a : pairCells d n k₀ j.1) (b : pairCells d n k₀ j'.1) (hab : a.1 = b.1)
        (ω' : ℤ → ShellField d) :
        R j a ω' = R j' b ω' := by
      subst j'
      rw [Subtype.ext hab]
    rw [hD, H.2.2]
    exact key hji _ _ (congrArg (y.1 - ·) H.2.2) _
  have hedge (ω : ℤ → ShellField d) :
      ENNReal.ofReal (cellAvg _ (fun y : pairCells d n k₀ i.1 ↦
        vecNorm (D y.1 ω) ^ p)) = F (envPull 1 x ω) := by
    dsimp only [F]
    rw [cellAvg, cellAvg, Nat.card_congr E,
      ← finsum_comp_equiv (f := fun z : pairCells d n k₀ j.1 ↦
        vecNorm (R j z (envPull 1 x ω)) ^ p) E]
    refine congrArg ENNReal.ofReal (congrArg (fun t : ℝ ↦ t / Nat.card (pairCells d n k₀ j.1)) ?_)
    exact finsum_congr fun y ↦ by rw [hpts]
  have hFm : Measurable[completedSigma M] F := by
    classical
    let : Fintype (pairCells d n k₀ j.1) := @Fintype.ofFinite _ (Proof.finite_pairCells j.1)
    apply so_measurable_completed M
    simp only [F, cellAvg, finsum_eq_sum_of_fintype, div_eq_mul_inv]
    exact ((Finset.aemeasurable_fun_sum _ fun z _ ↦
      (rootNear_continuous_vecNorm.measurable.comp_aemeasurable
        (hR j z)).pow_const p).mul_const _).ennreal_ofReal
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  let f (ω : ℤ → ShellField d) := X (envPull 1 (-x) ω) ^ p * F ω
  have hm := so_measurePreserving_completed M hrot x
  have hm' := so_measurePreserving_completed M hrot (-x)
  have hf : Measurable[completedSigma M] f := ((hX.comp hm'.measurable).pow_const _).mul hFm
  calc
    _ = ∫⁻ ω, f (envPull 1 x ω) ∂completedLaw M := by
      refine lintegral_congr fun ω ↦ ?_
      rw [hedge]
      simp only [f, so_envPull_one_add, neg_add_cancel, so_envPull_one_zero]
    _ = _ := hm.lintegral_comp hf

/-- Stationarity of the weighted defect moment of one grandchild. -/
theorem so_lintegral_defect_translate (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hrot : IsRotationInvariant M) {n k₀ k l m : ℤ}
    (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l) (i : pairIndex d n k₀ k m)
    (e' : Vec d) (p : ℝ) (X : (ℤ → ShellField d) → ℝ≥0∞) (hX : Measurable[completedSigma M] X) :
    let x := latticePt n (soCentre n l i.1.2)
    let j := so_chain_pair n k₀ k l hs i.1.2
    (∫⁻ ω, X ω ^ p * ENNReal.ofReal
      (cellAvg _ (fun y : pairCells d n k₀ i.1 ↦ vecNorm (so_chain_defect M hs e' y.1 ω) ^ p))
      ∂completedLaw M) =
    ∫⁻ ω, X (envPull 1 (-x) ω) ^ p * ENNReal.ofReal
      (cellAvg _ (fun y : pairCells d n k₀ j.1 ↦ vecNorm (obsRemW M hs e' y ω) ^ p)) ∂completedLaw M :=
  so_lintegral_translate_of_vectors M hrot hs i (so_chain_defect_eq M hs e')
    (fun j z ↦ so_obsRemW_aemeasurable M hM hs j z e') p X hX

end AnomalousScaling.SecondOrder
