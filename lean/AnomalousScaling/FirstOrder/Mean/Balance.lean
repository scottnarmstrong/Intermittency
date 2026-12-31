module

public import AnomalousScaling.FirstOrder.Mean.Covariance
public import AnomalousScaling.FirstOrder.Mean.Symmetry
public import AnomalousScaling.FirstOrder.Mean.InnerMean
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Prelim.Pullback.Measurable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The expected slope recurrence

A diagonal entry of the averaged matrix identity gives the scalar inequality in
AZ Theorem 3.15 (13:511–524).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Proof AnomalousScaling.Root
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.FirstOrder

variable {d : ℕ} {n L' L m : ℤ}

private theorem mean_integral_entry {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Mat d} (hX : Integrable X μ) (a b : Fin d) :
    ∫ ω, X ω a b ∂μ = (∫ ω, X ω ∂μ) a b :=
  ((Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap.integral_comp_comm hX)

private theorem mean_finsum_div_abs_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ} {C : ℝ} (h : ∀ i, |f i| ≤ C) :
    |(∑ᶠ i, f i) / Nat.card ι| ≤ C := by
  classical
  have hc : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ h i).trans_eq (by simp [mul_comm]))

/-- The diagonal entry of the mean balance gives the scalar recurrence with the sum of the
covariance and remainder error bounds. -/
theorem abs_coarseSlope_mean_balance_le [NeZero d] (M : ABKModel d) {γ cstar : ℝ}
    (hd : 2 ≤ d) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (hS : ∀ i, Integrable (coarseSlope M hs i) M.P.toMeasure)
    {A B K E : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hQtop : ∀ i : pairIndex d n L' L m, ∀ᵐ ω ∂M.P.toMeasure, matrixOperatorNorm
      (innerMatrix M.nu_pos L' (latticePt n i.1.2) ω - (1 + betaAt M L') • (1 : Mat d)) ≤ K)
    (hQ₂ : ∀ i : pairIndex d n L' L m, eLpNorm (fun ω ↦ matrixOperatorNorm
      (innerMatrix M.nu_pos L' (latticePt n i.1.2) ω - (1 + betaAt M L') • (1 : Mat d)))
      2 M.P.toMeasure ≤ ENNReal.ofReal A)
    (hX₂ : ∀ i, eLpNorm (fun ω ↦ matrixOperatorNorm (condSlope M hs i ω))
      2 (completedLaw M) ≤ ENNReal.ofReal B)
    (hE : ∀ (i : pairIndex d n L' L m) (a : Fin d),
      let Z := fun ω ↦ cellAvg _ (fun y : pairCells d n L' i.1 ↦ remainderW M hs y ω a a)
      Integrable Z M.P.toMeasure ∧ |∫ ω, Z ω ∂M.P.toMeasure| ≤ E) :
    |(1 + betaAt M L') * meanSlope M hs - betaAt M m + betaAt M L| ≤ d * A * B + E := by
  classical
  let μ := M.P.toMeasure
  let a : Fin d := ⟨0, by omega⟩
  let I := pairIndex d n L' L m
  let J := subcubeIndex d n (L - 2) (m - 2)
  let : Fintype I := @Fintype.ofFinite I (finite_pairIndex d n L' L m)
  let : Fintype J := ((finite_cellIndex d n (m - 2)).subset fun _ hz ↦ hz.2).fintype
  let : Nonempty I := ⟨⟨(0, 0), ⟨fun _ ↦ dvd_zero _, recurrence_zero_mem_cellIndex _ _ _⟩,
    ⟨fun k ↦ by simp, by rw [sub_self]; exact recurrence_zero_mem_cellIndex _ _ _⟩⟩⟩
  let : Nonempty J := ⟨⟨0, fun _ ↦ dvd_zero _, recurrence_zero_mem_cellIndex _ _ _⟩⟩
  let Z (ω : ℤ → ShellField d) (i : I) := cellAvg _
    (fun y : pairCells d n L' i.1 ↦ remainderW M hs y ω a a)
  let G (ω : ℤ → ShellField d) (i : I) :=
    (innerMatrix M.nu_pos L' (latticePt n i.1.2) ω * coarseSlope M hs i ω) a a
  let D (z : J) := cube (latticePt n z.1) (L - 2)
  have hD (z : J) : MeasurableSet (D z) ∧ D z ⊆ cube (latticePt n 0) m ∧ 0 < volume (D z) :=
    subcube_subset_cube (x := 0) (v := z.1) (by omega : L - 2 ≤ L) hs.2.2
      (by simpa only [sub_zero] using z.2)
  let F (ω : ℤ → ShellField d) (z : J) :=
    (innerMatrix M.nu_pos L (latticePt n z.1) ω *
      (1 + freshMatrix M (latticePt n 0) m (m - L).toNat (D z) (hD z) ω)) a a
  have hpoint (ω : ℤ → ShellField d) :
      innerMatrix M.nu_pos m 0 ω a a = cellAvg J (F ω) + (∑ᶠ i, (G ω i + Z ω i)) / Nat.card I := by
    let P (i : I) (y : pairCells d n L' i.1) := parentCell M hs y ω a a
    let Q (i : I) (y : pairCells d n L' i.1) := (childCell M hs y ω * (1 + blockFresh M hs i ω)) a a
    let R (i : I) (y : pairCells d n L' i.1) := (grandCell M hs y ω * coarseSlope M hs i ω) a a
    let U (i : I) (y : pairCells d n L' i.1) := remainderW M hs y ω a a
    have he (i : I) (y : pairCells d n L' i.1) : P i y = Q i y + (R i y + U i y) := by
      change parentCell M hs y ω a a = _
      simp only [Q, R, U, remainderW, Matrix.sub_apply]
      ring
    let : Fintype (Σ i : I, pairCells d n L' i.1) :=
      @Fintype.ofFinite _ (finite_pairCellSigma d n L' L m)
    have hsplit : pairCellAvg P = pairCellAvg Q + pairCellAvg (fun i y ↦ R i y + U i y) := by
      simp only [pairCellAvg_eq_sum, he, Finset.sum_add_distrib, add_div]
    rw [← pairCellAvg_parent_entry M hs, hsplit, pairCellAvg_child_entry M hs, pairCellAvg_eq_pairAvg]
    congr 2
    refine congrArg (fun f : I → ℝ ↦ ∑ᶠ i, f i) (funext fun i ↦ ?_)
    let : Fintype (pairCells d n L' i.1) := @Fintype.ofFinite _ (finite_pairCells i.1)
    have he' : cellAvg _ (fun y ↦ R i y + U i y) = cellAvg _ (R i) + cellAvg _ (U i) := by
      simp only [cellAvg, finsum_eq_sum_of_fintype, Finset.sum_add_distrib, add_div]
    rw [he', cellAvg_grand_entry M hs i ω a a]
  have hF (z : J) := integral_innerMatrix_mul_one_add_fresh M hM (latticePt n 0)
    (latticePt n z.1) hs.2.2 (D z) (hD z) a a
  have hFc (z : J) : ∫ ω, F ω z ∂μ = 1 + betaAt M L := by
    exact (hF z).2.trans ((mean_integral_entry (Fresh.integrable_innerMatrix M M.nu_pos L _) a a).trans
      (by rw [integral_innerMatrix_eq_betaAt M hR hd hcstar, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]))
  have hFavg : ∫ ω, cellAvg J (F ω) ∂μ = 1 + betaAt M L := by
    rw [recurrence_integral_cellAvg (fun z ↦ (hF z).1)]
    rw [show (fun z : J ↦ ∫ ω, F ω z ∂μ) = fun _ ↦ 1 + betaAt M L from funext hFc]
    have hc : (Fintype.card J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [cellAvg, finsum_eq_sum_of_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Nat.card_eq_fintype_card, mul_div_cancel_left₀ _ hc]
  have hG (i : I) := coarseSlope_inner_covariance M hs i (hS i) hA hB
    (hQtop i) (hQ₂ i) (hX₂ i) a a
  have hintGZ : Integrable (fun ω ↦ (∑ᶠ i, (G ω i + Z ω i)) / Nat.card I) μ := by
    simp only [finsum_eq_sum_of_fintype]
    exact (integrable_finsetSum _ fun i _ ↦ (hG i).1.add (hE i a).1).div_const _
  have hbal : 1 + betaAt M m = 1 + betaAt M L +
      (∑ᶠ i, ((∫ ω, G ω i ∂μ) + (∫ ω, Z ω i ∂μ))) / Nat.card I := by
    calc
      _ = ∫ ω, innerMatrix M.nu_pos m 0 ω a a ∂μ := by
        rw [mean_integral_entry (Fresh.integrable_innerMatrix M M.nu_pos m 0),
          integral_innerMatrix_eq_betaAt M hR hd hcstar, Matrix.smul_apply,
          Matrix.one_apply_eq, smul_eq_mul, mul_one]
      _ = _ := by
        simp_rw [hpoint]
        rw [integral_add (recurrence_integrable_cellAvg (fun z ↦ (hF z).1)) hintGZ, hFavg]
        simp only [finsum_eq_sum_of_fintype, integral_div]
        have hi (i : I) : Integrable (fun ω ↦ G ω i + Z ω i) μ := (hG i).1.add (hE i a).1
        rw [integral_finsetSum _ (fun i _ ↦ hi i)]
        congr 2
        exact Finset.sum_congr rfl fun i _ ↦ integral_add (hG i).1 (hE i a).1
  let S (i : I) := ∫ ω, coarseSlope M hs i ω a a ∂μ
  have havg : (∑ᶠ i, S i) / Nat.card I = meanSlope M hs := by
    have he := congrFun (congrFun (average_integral_coarseSlope_eq M hs hS) a) a
    simp only [finsum_eq_sum_of_fintype, Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at he ⊢
    have hse (i : I) : S i = (∫ ω, coarseSlope M hs i ω ∂μ) a a := mean_integral_entry (hS i) a a
    simp_rw [hse]
    rwa [div_eq_mul_inv, mul_comm]
  let err (i : I) := (∫ ω, G ω i ∂μ) - (1 + betaAt M L') * S i + ∫ ω, Z ω i ∂μ
  have herr (i : I) : |err i| ≤ d * A * B + E :=
    (abs_add_le _ _).trans (add_le_add (hG i).2 (hE i a).2)
  have he : (∑ᶠ i, err i) / Nat.card I =
      betaAt M m - betaAt M L - (1 + betaAt M L') * meanSlope M hs := by
    rw [← havg]
    simp only [finsum_eq_sum_of_fintype, Finset.sum_add_distrib] at hbal
    simp only [err, finsum_eq_sum_of_fintype, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    calc
      _ = ((∑ i, ∫ ω, G ω i ∂μ) + ∑ i, ∫ ω, Z ω i ∂μ) / Nat.card I -
          (1 + betaAt M L') * ((∑ i, S i) / Nat.card I) := by ring
      _ = _ := by linarith only [hbal]
  rw [show (1 + betaAt M L') * meanSlope M hs - betaAt M m + betaAt M L =
    -((∑ᶠ i, err i) / Nat.card I) by rw [he]; ring, abs_neg]
  exact mean_finsum_div_abs_le herr

end AnomalousScaling.FirstOrder
