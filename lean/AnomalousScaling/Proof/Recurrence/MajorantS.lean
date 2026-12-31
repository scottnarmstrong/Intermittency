module

public import AnomalousScaling.Proof.Recurrence.LinearBlock
import AnomalousScaling.Proof.Recurrence.ErrorIntegral
import AnomalousScaling.Fresh.Vector.Moments
import AnomalousScaling.Root.Defs.Expansion
import Mathlib.Probability.Independence.Integration
import Algsuperdiff.Assumptions.ShellField.J2Observable

/-! # The norm of the lagged majorant (s) -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Proof

variable {d : ℕ} {n L' L m : ℤ}

theorem recurrence_integrable_pairCellAvg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → ℝ}
    (hf : ∀ i y, Integrable (fun ω ↦ f ω i y) μ) :
    Integrable (fun ω ↦ pairCellAvg (f ω)) μ := by
  classical
  let : Fintype (pairIndex d n L' L m) := @Fintype.ofFinite _ (finite_pairIndex d n L' L m)
  simp_rw [pairCellAvg_eq_pairAvg, finsum_eq_sum_of_fintype, div_eq_mul_inv]
  refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).mul_const _
  let : Finite (pairCells d n L' i.1) := finite_pairCells i.1
  exact recurrence_integrable_cellAvg (hf i)

theorem recurrence_pairCellAvg_mono
    {f g : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → ℝ} (h : ∀ i y, f i y ≤ g i y) :
    pairCellAvg f ≤ pairCellAvg g := by
  classical
  let ι := (Σ i : pairIndex d n L' L m, pairCells d n L' i.1)
  let : Fintype ι := @Fintype.ofFinite _ (finite_pairCellSigma d n L' L m)
  simp only [pairCellAvg_eq_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun (z : ι) _ ↦ h z.1 z.2)
    (Nat.cast_nonneg _)

theorem recurrence_pairCellAvg_const_mul
    (c : ℝ) (f : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → ℝ) :
    pairCellAvg (fun i y ↦ c * f i y) = c * pairCellAvg f := by
  classical
  let ι := (Σ i : pairIndex d n L' L m, pairCells d n L' i.1)
  let : Fintype ι := @Fintype.ofFinite _ (finite_pairCellSigma d n L' L m)
  simp only [pairCellAvg_eq_sum, ← mul_div_assoc, Finset.mul_sum]

/-- The order-`p` moment of the majorant `s`, for an arbitrary family of vectors independent of the
lagged factors. -/
theorem recurrence_family_majorant_bound [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ} (hp : 0 ≤ p)
    {P : pairIndex d n L' L m → Ω → Mat d} (hP : ∀ i, AEMeasurable (P i) μ)
    (X : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → Ω → Vec d)
    (hX : ∀ i y, AEMeasurable (X i y) μ) (hind : ∀ i y, IndepFun (P i) (X i y) μ)
    (hInt : ∀ i y, Integrable (fun ω ↦ vecNorm (X i y ω) ^ p) μ) {D : ℝ}
    (hD : ∀ i, cellAvg _ (fun y ↦ ∫ ω, vecNorm (X i y ω) ^ p ∂μ) = D)
    {A : ℝ} (hA : 0 ≤ A)
    (hexp : ∀ i, (∫⁻ ω, ENNReal.ofReal (Real.exp (16 * p * matrixOperatorNorm (P i ω - 1))) ∂μ) ≤
      ENNReal.ofReal A) :
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg (fun i y ↦ (Real.exp (matrixOperatorNorm (P i ω - 1)) *
      vecNorm (X i y ω)) ^ p)) ∂μ) ≤ ENNReal.ofReal A * ENNReal.ofReal D := by
  classical
  let : MeasurableSpace.CountablyGenerated (Mat d) :=
    inferInstanceAs (MeasurableSpace.CountablyGenerated (Fin d → Fin d → ℝ))
  let I := pairIndex d n L' L m
  let : Fintype I := @Fintype.ofFinite I (finite_pairIndex d n L' L m)
  let : Nonempty I := recurrence_nonempty_pairIndex d n L' L m
  let s (ω : Ω) (i : I) (y : pairCells d n L' i.1) :=
    (Real.exp (matrixOperatorNorm (P i ω - 1)) * vecNorm (X i y ω)) ^ p
  let g (i : I) (y : pairCells d n L' i.1) := ∫ ω, vecNorm (X i y ω) ^ p ∂μ
  have hg : pairCellAvg g = D := by
    have hh (i : I) : cellAvg _ (g i) = D := hD i
    simp only [pairCellAvg_eq_pairAvg, hh, finsum_eq_sum_of_fintype, Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hp0 : 0 ≤ p := hp
  have hh (i : I) (y : pairCells d n L' i.1) :
      Integrable (fun ω ↦ s ω i y) μ ∧
        (∫ ω, s ω i y ∂μ) ≤ A * g i y := by
    let V (T : Mat d) := Real.exp (p * matrixOperatorNorm (T - 1))
    let Q (x : Vec d) := vecNorm x ^ p
    have hV : Measurable V := (Real.continuous_exp.comp
      ((ShellField.continuous_matrixOperatorNorm.comp (continuous_id.sub continuous_const)).const_mul p)).measurable
    have hQ : Measurable Q := (AnomalousScaling.Fresh.Vector.continuous_euclideanVecNorm.rpow_const (fun _ ↦ Or.inr hp0)).measurable
    have heq (ω) : s ω i y = V (P i ω) * Q (X i y ω) := by
      dsimp [s, V, Q]
      rw [Real.mul_rpow (by positivity) (vecNorm_nonneg _), ← Real.exp_mul, mul_comm p]
    have hXae := hX i y
    have hPae := hP i
    have hPar := hind i y
    have hE : (∫⁻ ω, ENNReal.ofReal (V (P i ω)) ∂μ) ≤ ENNReal.ofReal A := by
      refine (lintegral_mono fun ω ↦ ?_).trans (hexp i)
      apply ENNReal.ofReal_le_ofReal
      dsimp [V]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hp]) (matrixOperatorNorm_nonneg _))
    let S := ENNReal.ofReal (g i y)
    have hSfin : S < ⊤ := ENNReal.ofReal_lt_top
    have hSreal : S.toReal = g i y := ENNReal.toReal_ofReal (integral_nonneg fun _ ↦
      Real.rpow_nonneg (vecNorm_nonneg _) _)
    rw [← hSreal]
    refine recurrence_integral_of_nonneg_bound (F := fun ω ↦ s ω i y) (?_) (fun ω ↦ Real.rpow_nonneg
      (mul_nonneg (Real.exp_pos _).le (vecNorm_nonneg _)) _) hA hSfin ?_
    · simp_rw [heq]
      exact (hV.comp_aemeasurable hPae).mul (hQ.comp_aemeasurable hXae)
    · have hV0 (ω) : 0 ≤ V (P i ω) := (Real.exp_pos _).le
      simp_rw [heq, ENNReal.ofReal_mul (hV0 _)]
      have hprod :
          (∫⁻ ω, ENNReal.ofReal (V (P i ω)) *
            ENNReal.ofReal (Q (X i y ω)) ∂μ) =
          (∫⁻ ω, ENNReal.ofReal (V (P i ω)) ∂μ) *
            ∫⁻ ω, ENNReal.ofReal (Q (X i y ω)) ∂μ :=
        lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
          (hV.comp_aemeasurable hPae).ennreal_ofReal (hQ.comp_aemeasurable hXae).ennreal_ofReal
          (hPar.comp hV.ennreal_ofReal hQ.ennreal_ofReal)
      rw [hprod, ← ofReal_integral_eq_lintegral_ofReal (hInt i y)
        (ae_of_all _ fun ω ↦ Real.rpow_nonneg (vecNorm_nonneg _) _)]
      exact mul_le_mul' hE le_rfl
  change (∫⁻ ω, ENNReal.ofReal (pairCellAvg (s ω)) ∂μ) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal
    (recurrence_integrable_pairCellAvg (fun i y ↦ (hh i y).1))
    (ae_of_all _ fun ω ↦ div_nonneg
      (finsum_nonneg fun i ↦ finsum_nonneg fun y ↦ Real.rpow_nonneg
        (mul_nonneg (Real.exp_pos _).le (vecNorm_nonneg _)) _)
      (finsum_nonneg fun _ ↦ Nat.cast_nonneg _)),
    recurrence_integral_pairCellAvg_sections (fun i y ↦ (hh i y).1)]
  refine (ENNReal.ofReal_le_ofReal (recurrence_pairCellAvg_mono fun i y ↦ (hh i y).2)).trans_eq ?_
  rw [recurrence_pairCellAvg_const_mul, hg, ENNReal.ofReal_mul hA]

/-- Independence and stationarity bound the order-(p) moment of the majorant (s). -/
theorem recurrence_s_majorant_bound (M : ABKModel d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 256) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1)
    {p : ℝ} (hp : 2 ≤ p) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (hS : let _ := neZero_of_model M; structureFunction M n e e' p L' < ⊤)
    (hP : ∀ i, Measurable[sigmaIoc M L' m] (laggedFactor M hs i))
    (hlocal : ∀ i : pairIndex d n L' L m,
      Measurable[sigmaLE M L' (cube (latticePt n i.1.2) L')]
        (fun ω (y : pairCells d n L' i.1) ↦ grandCell M hs y ω))
    (hind : ∀ i, Indep (MeasurableSpace.comap (laggedFactor M hs i) inferInstance)
      (sigmaLE M L' Set.univ) M.P.toMeasure)
    {A : ℝ} (hA : 0 ≤ A)
    (hexp : ∀ i, (∫⁻ ω, ENNReal.ofReal (Real.exp (16 * p * matrixOperatorNorm
      (laggedFactor M hs i ω - 1))) ∂M.P.toMeasure) ≤ ENNReal.ofReal A) :
    let _ := neZero_of_model M
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg (fun i y ↦ (Real.exp (matrixOperatorNorm
      (laggedFactor M hs i ω - 1)) * vecNorm (obsGrand M hs e' y ω)) ^ p)) ∂M.P.toMeasure)
      ≤ ENNReal.ofReal A * structureFunction M n e e' p L' := by
  let : NeZero d := neZero_of_model M
  obtain ⟨hPm, hXm, hPX, hInt, hD⟩ :=
    recurrence_obsGrand_family M hγ hcstar hM hR he he' hp hs hS hP hlocal hind
  refine (recurrence_family_majorant_bound (zero_le_two.trans hp) hPm
    (fun i y ↦ obsGrand M hs e' y) hXm hPX hInt hD hA hexp).trans_eq ?_
  rw [ENNReal.ofReal_toReal hS.ne]

end AnomalousScaling.Proof
