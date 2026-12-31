module

public import AnomalousScaling.Proof.Recurrence.LinearIdentity
public import AnomalousScaling.Frozen.Defs.laggedFactor
import AnomalousScaling.Proof.Recurrence.LaggedMoment
import AnomalousScaling.Root.Defs.Expansion

/-! # The test and mean-slope estimate for the linear term -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Proof

variable {d : ℕ} {n L' L m : ℤ}

theorem recurrence_measurable_obsGrand
    (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (e' : Vec d)
    (i : pairIndex d n L' L m)
    (h : Measurable[sigmaLE M L' (cube (latticePt n i.1.2) L')]
        (fun ω (y : pairCells d n L' i.1) ↦ grandCell M hs y ω))
    (y : pairCells d n L' i.1) :
    Measurable[sigmaLE M L' (cube (latticePt n i.1.2) L')] (obsGrand M hs e' y) := by
  have hc : Continuous (fun Q : Mat d ↦ matVecMul (matTranspose Q) e') := by
    unfold matVecMul matTranspose
    fun_prop
  exact hc.measurable.comp ((measurable_pi_apply y).comp h)

/-- The rank-one test satisfies the two bounds in Theorem 3.18. -/
theorem recurrence_linear_test_bounds [NeZero d] {p : ℝ} (hp : 2 ≤ p) (x : Vec d)
    {S : ℝ} (hS : 0 ≤ S) (A A' : Mat d) :
    matrixOperatorNorm (recurrenceTest p x A) ≤
        Real.exp ((p - 1) * matrixOperatorNorm (A - 1)) * (S + vecNorm x ^ p) ∧
    matrixOperatorNorm (recurrenceTest p x A - recurrenceTest p x A') ≤
        p * Real.exp ((p - 2) * (matrixOperatorNorm (A - 1) +
          matrixOperatorNorm (A - A'))) * matrixOperatorNorm (A - A') * (S + vecNorm x ^ p) := by
  have hx := vecNorm_nonneg x
  have hA := matrixOperatorNorm_nonneg (A - A')
  refine ⟨(recurrenceTest_norm_le hp x A).trans ?_,
    (recurrenceTest_sub_norm_le hp x A A').trans ?_⟩
  · gcongr
    exact le_add_of_nonneg_left hS
  · gcongr
    · linarith
    · exact le_add_of_nonneg_left hS

/-- The expected test against the mean slope, for an arbitrary family of vectors independent of
the lagged factors (AZ Lemma `l.inc.recurrence`). -/
theorem recurrence_family_mean_linear_term [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ} (hp : 2 ≤ p)
    {P : pairIndex d n L' L m → Ω → Mat d} (hP : ∀ i, AEMeasurable (P i) μ)
    (X : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → Ω → Vec d)
    (hX : ∀ i y, AEMeasurable (X i y) μ) (hind : ∀ i y, IndepFun (P i) (X i y) μ)
    (hInt : ∀ i y, Integrable (fun ω ↦ vecNorm (X i y ω) ^ p) μ) {D k : ℝ}
    (hD : ∀ i, cellAvg _ (fun y ↦ ∫ ω, vecNorm (X i y ω) ^ p ∂μ) = D)
    (hstat : ∀ i i' (B : Mat d),
      cellAvg _ (fun y ↦ ∫ ω, matInner (recurrenceTest p (X i y ω) 1) B ∂μ) =
        cellAvg _ (fun y ↦ ∫ ω, matInner (recurrenceTest p (X i' y ω) 1) B ∂μ))
    {B A : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hfour : ∀ i, eLpNorm (fun ω ↦ matrixOperatorNorm (P i ω - 1)) 4 μ ^ 2 ≤ ENNReal.ofReal B)
    (hexp : ∀ i, (∫⁻ ω, ENNReal.ofReal (Real.exp (16 * p * matrixOperatorNorm (P i ω - 1))) ∂μ) ≤
      ENNReal.ofReal A)
    (K : pairIndex d n L' L m → Mat d) {ksize : ℝ}
    (hksize : ∀ i, matrixOperatorNorm (K i) ≤ ksize)
    (hK : (Nat.card (pairIndex d n L' L m) : ℝ)⁻¹ • (∑ᶠ i, K i) = k • (1 : Mat d)) :
    let F (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) (ω : Ω) :=
      matInner (recurrenceTest p (X i y ω) (P i ω)) (K i)
    (∀ i y, Integrable (F i y) μ) ∧
    |(∫ ω, pairCellAvg (fun i y ↦ F i y ω) ∂μ) - k * D| ≤
      (d : ℝ) * (p - 1) * ksize * Real.sqrt B * Real.sqrt A * D := by
  classical
  let I := pairIndex d n L' L m
  let : Fintype I := @Fintype.ofFinite I (finite_pairIndex d n L' L m)
  let : Nonempty I := recurrence_nonempty_pairIndex d n L' L m
  let F (i : I) (y : pairCells d n L' i.1) (ω : Ω) :=
    matInner (recurrenceTest p (X i y ω) (P i ω)) (K i)
  let F₀ (i : I) (y : pairCells d n L' i.1) (ω : Ω) :=
    matInner (recurrenceTest p (X i y ω) 1) (K i)
  let G (i : I) (y : pairCells d n L' i.1) := ∫ ω, vecNorm (X i y ω) ^ p ∂μ
  let D' := (d : ℝ) * (p - 1) * ksize * Real.sqrt B * Real.sqrt A
  have hGi : pairCellAvg G = D := by
    simp only [pairCellAvg_eq_pairAvg]
    have hPoint (i : I) : cellAvg _ (G i) = D := hD i
    simp only [hPoint, finsum_eq_sum_of_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Nat.card_eq_fintype_card]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hh (i : I) (y : pairCells d n L' i.1) : Integrable (F i y) μ ∧
      |(∫ ω, F i y ω ∂μ) - (∫ ω, F₀ i y ω ∂μ)| ≤ D' * G i y := by
    have h := recurrence_lagged_test_replace hp hB hA (hP i) (hX i y) (hind i y) (hInt i y)
      (hfour i) (hexp i) (K i)
    refine ⟨h.1, h.2.2.trans ?_⟩
    change (d : ℝ) * (p - 1) * matrixOperatorNorm (K i) * Real.sqrt B * Real.sqrt A * G i y ≤
      D' * G i y
    have hGn : 0 ≤ G i y := integral_nonneg fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _
    have hp1 : 0 ≤ p - 1 := by linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hksize i) (mul_nonneg (Nat.cast_nonneg _) hp1))
          (Real.sqrt_nonneg B))
        (Real.sqrt_nonneg A)) hGn
  refine ⟨fun i y ↦ (hh i y).1, ?_⟩
  change |(∫ ω, pairCellAvg (fun i y ↦ F i y ω) ∂μ) - _| ≤ D' * _
  rw [recurrence_integral_pairCellAvg_sections (fun i y ↦ (hh i y).1),
    ← recurrence_family_linear_identity hp X hX hInt hD hstat K hK]
  let ι := (Σ i : I, pairCells d n L' i.1)
  let : Fintype ι := @Fintype.ofFinite _ (finite_pairCellSigma d n L' L m)
  rw [← hGi]
  change |pairCellAvg (fun i y ↦ ∫ ω, F i y ω ∂μ) -
    pairCellAvg (fun i y ↦ ∫ ω, F₀ i y ω ∂μ)| ≤ D' * pairCellAvg G
  simp only [pairCellAvg_eq_sum, ← mul_div_assoc, ← sub_div, abs_div, Nat.abs_cast, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun (z : ι) _ ↦ (hh z.1 z.2).2)) (Nat.cast_nonneg _)

/-- The grandchild observations are independent of the lagged factors, both are measurable, and the
average moment of the observations on a grandchild is the structure function. -/
theorem recurrence_obsGrand_family
    (M : ABKModel d) {γ cstar : ℝ}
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
      (sigmaLE M L' Set.univ) M.P.toMeasure) :
    let _ := neZero_of_model M
    (∀ i, AEMeasurable (laggedFactor M hs i) M.P.toMeasure) ∧
    (∀ (i : pairIndex d n L' L m) (y : pairCells d n L' i.1),
      AEMeasurable (obsGrand M hs e' y) M.P.toMeasure) ∧
    (∀ (i : pairIndex d n L' L m) (y : pairCells d n L' i.1),
      IndepFun (laggedFactor M hs i) (obsGrand M hs e' y) M.P.toMeasure) ∧
    (∀ (i : pairIndex d n L' L m) (y : pairCells d n L' i.1),
      Integrable (fun ω ↦ vecNorm (obsGrand M hs e' y ω) ^ p) M.P.toMeasure) ∧
    ∀ i : pairIndex d n L' L m, cellAvg _ (fun y : pairCells d n L' i.1 ↦
      ∫ ω, vecNorm (obsGrand M hs e' y ω) ^ p ∂M.P.toMeasure) =
        (structureFunction M n e e' p L').toReal := by
  let : NeZero d := neZero_of_model M
  let : MeasurableSpace.CountablyGenerated (Mat d) :=
    inferInstanceAs (MeasurableSpace.CountablyGenerated (Fin d → Fin d → ℝ))
  have hX (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :=
    recurrence_measurable_obsGrand M hs e' i (hlocal i) y
  have hG := recurrence_grand_moments M hγ hcstar hM hR he he' hp hs hS
  exact ⟨fun i ↦ recurrence_aemeasurable_sigmaIoc (hP i), fun i y ↦ NullMeasurable.aemeasurable
    ((hX i y).mono (AnomalousScaling.Root.sigmaLE_le_completedSigma M L' _) le_rfl),
    fun i y ↦ recurrence_indepFun_sigmaLE (hind i) (hX i y), fun i ↦ (hG i).1, fun i ↦ (hG i).2⟩

/-- The expected test against the mean slope differs from the identity test by the weighted
lagged deviation. -/
theorem recurrence_mean_linear_term
    (M : ABKModel d) {γ cstar : ℝ}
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
    {B A : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hfour : ∀ i, eLpNorm (fun ω ↦ matrixOperatorNorm (laggedFactor M hs i ω - 1)) 4
      M.P.toMeasure ^ 2 ≤ ENNReal.ofReal B)
    (hexp : ∀ i, (∫⁻ ω, ENNReal.ofReal (Real.exp (16 * p * matrixOperatorNorm
      (laggedFactor M hs i ω - 1))) ∂M.P.toMeasure) ≤ ENNReal.ofReal A)
    (K : pairIndex d n L' L m → Mat d) {ksize : ℝ}
    (hksize : ∀ i, matrixOperatorNorm (K i) ≤ ksize)
    (hK : (Nat.card (pairIndex d n L' L m) : ℝ)⁻¹ • (∑ᶠ i, K i) =
      meanSlope M hs • (1 : Mat d)) :
    let _ := neZero_of_model M
    let F (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) :=
      matInner (recurrenceTest p (obsGrand M hs e' y ω) (laggedFactor M hs i ω)) (K i)
    (∀ i y, Integrable (F i y) M.P.toMeasure) ∧
    |(∫ ω, pairCellAvg (fun i y ↦ F i y ω) ∂M.P.toMeasure) -
      meanSlope M hs * (structureFunction M n e e' p L').toReal| ≤
      (d : ℝ) * (p - 1) * ksize * Real.sqrt B * Real.sqrt A *
        (structureFunction M n e e' p L').toReal := by
  let : NeZero d := neZero_of_model M
  obtain ⟨hPm, hXm, hPX, hInt, hD⟩ :=
    recurrence_obsGrand_family M hγ hcstar hM hR he he' hp hs hS hP hlocal hind
  exact recurrence_family_mean_linear_term hp hPm (fun i y ↦ obsGrand M hs e' y) hXm hPX hInt hD
    (recurrence_grand_linear_test M hγ hcstar hM hR he he' hp hs hS) hB hA hfour hexp K hksize hK

end AnomalousScaling.Proof
