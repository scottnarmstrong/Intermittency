module

public import AnomalousScaling.Proof.Recurrence.Observations
public import AnomalousScaling.Proof.Recurrence.Matrix
public import AnomalousScaling.Frozen.Defs.meanSlope
import AnomalousScaling.Prelim.Pullback.Measurable
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! # The scalar mean of the identity test in Step 5 -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Proof

variable {d : ℕ} {n L' L m : ℤ}

private theorem matInner_recurrenceTest_one {p : ℝ} (hp : 2 ≤ p) (x : Vec d) :
    matInner (recurrenceTest p x 1) 1 = vecNorm x ^ p := by
  rw [recurrenceTest, matInner_vecMulVec]
  have htrans : matTranspose (1 : Mat d) = 1 := Matrix.transpose_one
  simp only [htrans, show ∀ v : Vec d, matVecMul (1 : Mat d) v = v from Matrix.one_mulVec]
  change vecDot (vecNorm x ^ (p - 2) • x) x = _
  rw [vecDot_smul_left, ← vecNormSq, ← vecNorm_sq_eq_vecNormSq, ← Real.rpow_natCast,
    ← Real.rpow_add_of_nonneg (vecNorm_nonneg _) (sub_nonneg.mpr hp) (by positivity)]
  congr 1
  push_cast
  ring

theorem recurrence_nonempty_pairIndex (d : ℕ) (n L' L m : ℤ) :
    Nonempty (pairIndex d n L' L m) := by
  exact ⟨⟨(0, 0), by
    change (0 : Fin d → ℤ) ∈ subcubeIndex d n (L - 2) (m - 2) ∧
      (0 : Fin d → ℤ) - 0 ∈ subcubeIndex d n (L' - 2) (L - 2)
    rw [sub_self]
    exact ⟨⟨fun _ ↦ dvd_zero _, recurrence_zero_mem_cellIndex d n (m - 2)⟩,
      ⟨fun _ ↦ dvd_zero _, recurrence_zero_mem_cellIndex d n (L - 2)⟩⟩⟩⟩

/-- Pairing the identity test with the expected slopes, for an arbitrary family of vectors whose
second-order moment matrices do not depend on the pair (AZ Lemma `l.inc.recurrence`). -/
theorem recurrence_family_linear_identity [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ} (hp : 2 ≤ p)
    (X : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → Ω → Vec d)
    (hX : ∀ i y, AEMeasurable (X i y) μ)
    (hInt : ∀ i y, Integrable (fun ω ↦ vecNorm (X i y ω) ^ p) μ) {D k : ℝ}
    (hD : ∀ i, cellAvg _ (fun y ↦ ∫ ω, vecNorm (X i y ω) ^ p ∂μ) = D)
    (hstat : ∀ i i' (B : Mat d),
      cellAvg _ (fun y ↦ ∫ ω, matInner (recurrenceTest p (X i y ω) 1) B ∂μ) =
        cellAvg _ (fun y ↦ ∫ ω, matInner (recurrenceTest p (X i' y ω) 1) B ∂μ))
    (K : pairIndex d n L' L m → Mat d)
    (hK : (Nat.card (pairIndex d n L' L m) : ℝ)⁻¹ • (∑ᶠ i, K i) = k • (1 : Mat d)) :
    pairCellAvg (fun i y ↦ ∫ ω, matInner (recurrenceTest p (X i y ω) 1) (K i) ∂μ) = k * D := by
  classical
  let I := pairIndex d n L' L m
  let : Fintype I := @Fintype.ofFinite I (finite_pairIndex d n L' L m)
  let i₀ : I := Classical.choice (recurrence_nonempty_pairIndex d n L' L m)
  let : Fintype (pairCells d n L' i₀.1) :=
    @Fintype.ofFinite _ (finite_pairCells i₀.1)
  let F (B : Mat d) (x : Vec d) := matInner (recurrenceTest p x 1) B
  have hF (B : Mat d) : Measurable (F B) := by
    have hT := (continuous_recurrenceTest hp).comp
      (continuous_id.prodMk (continuous_const (X := Vec d) (y := (1 : Mat d))))
    have hI : Continuous (fun T : Mat d ↦ matInner T B) := by
      unfold matInner matTranspose Matrix.trace Matrix.diag
      simp only [Matrix.transpose_apply, Matrix.mul_apply]
      fun_prop
    exact (hI.comp hT).measurable
  have hIntF (i : I) (y : pairCells d n L' i.1) (B : Mat d) :
      Integrable (fun ω ↦ F B (X i y ω)) μ := by
    refine ((hInt i y).const_mul ((d : ℝ) * matrixOperatorNorm B)).mono'
      ((hF B).comp_aemeasurable (hX i y)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (recurrence_abs_matInner_le _ _).trans ?_
    have h := recurrenceTest_norm_le hp (X i y ω) (1 : Mat d)
    rw [sub_self, matrixOperatorNorm_zero, mul_zero, Real.exp_zero, one_mul] at h
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
      (matrixOperatorNorm_nonneg _)).trans_eq (by ring)
  let H (B : Mat d) := cellAvg _ (fun y ↦ ∫ ω, F B (X i₀ y ω) ∂μ)
  let HL : Mat d →ₗ[ℝ] ℝ :=
    { toFun := H
      map_add' := fun B C ↦ by
        have hPoint (x : Vec d) : F (B + C) x = F B x + F C x := by
          simp only [F, matInner, Matrix.mul_add, Matrix.trace_add]
        simp_rw [H, hPoint, integral_add (hIntF i₀ _ _) (hIntF i₀ _ _),
          cellAvg, finsum_eq_sum_of_fintype, Finset.sum_add_distrib, add_div]
      map_smul' := fun r B ↦ by
        change H (r • B) = r * H B
        have hPoint (x : Vec d) : F (r • B) x = r * F B x := by
          simp only [F, matInner, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        simp_rw [H, hPoint, integral_const_mul, cellAvg, finsum_eq_sum_of_fintype, ← Finset.mul_sum,
          ← mul_div_assoc] }
  have hOne : HL (1 : Mat d) = D := by
    change H 1 = _
    simp only [H, F, matInner_recurrenceTest_one hp]
    exact hD i₀
  rw [pairCellAvg_eq_pairAvg]
  have hall : (fun i : I ↦ cellAvg _ (fun y ↦ ∫ ω, matInner (recurrenceTest p (X i y ω) 1) (K i)
      ∂μ)) = fun i ↦ HL (K i) := funext fun i ↦ hstat i i₀ (K i)
  rw [hall]
  simp only [finsum_eq_sum_of_fintype] at hK ⊢
  rw [div_eq_inv_mul, ← smul_eq_mul, ← map_sum, ← map_smul, hK, map_smul, hOne, smul_eq_mul]

/-- The mean of the identity test of the cell vectors does not depend on the pair. -/
theorem recurrence_grand_linear_test
    (M : ABKModel d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 256) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1)
    {p : ℝ} (hp : 2 ≤ p) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (hS : let _ := neZero_of_model M; structureFunction M n e e' p L' < ⊤) :
    let _ := neZero_of_model M
    ∀ (i i' : pairIndex d n L' L m) (B : Mat d),
      cellAvg _ (fun y : pairCells d n L' i.1 ↦
        ∫ ω, matInner (recurrenceTest p (obsGrand M hs e' y ω) 1) B ∂M.P.toMeasure) =
      cellAvg _ (fun y : pairCells d n L' i'.1 ↦
        ∫ ω, matInner (recurrenceTest p (obsGrand M hs e' y ω) 1) B ∂M.P.toMeasure) := by
  classical
  let : NeZero d := neZero_of_model M
  let I := pairIndex d n L' L m
  let F (B Q : Mat d) := matInner
    (recurrenceTest p (matVecMul (matTranspose Q) e') 1) B
  have hF (B : Mat d) : Measurable (F B) := by
    have hX : Continuous (fun Q : Mat d ↦ matVecMul (matTranspose Q) e') := by
      unfold matVecMul matTranspose
      fun_prop
    have hT := (continuous_recurrenceTest hp).comp (hX.prodMk (continuous_const (y := (1 : Mat d))))
    have hI : Continuous (fun T : Mat d ↦ matInner T B) := by
      unfold matInner matTranspose Matrix.trace Matrix.diag
      simp only [Matrix.transpose_apply, Matrix.mul_apply]
      fun_prop
    exact (hI.comp hT).measurable
  have hG (i : I) := recurrence_grand_moments M hγ hcstar hM hR he he' hp hs hS i
  have hQ (i : I) (y : pairCells d n L' i.1) : Measurable (grandCell M hs y) := by
    refine Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ ?_
    exact measurable_cellMatrix M.nu_pos hs.1 y.2 a b
  have hInt (i : I) (y : pairCells d n L' i.1) (B : Mat d) :
      Integrable (fun ω ↦ F B (grandCell M hs y ω)) M.P.toMeasure := by
    refine ((hG i).1 y |>.const_mul ((d : ℝ) * matrixOperatorNorm B)).mono'
      ((hF B).comp (hQ i y)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (recurrence_abs_matInner_le _ _).trans ?_
    have h := recurrenceTest_norm_le hp (obsGrand M hs e' y ω) (1 : Mat d)
    rw [sub_self, matrixOperatorNorm_zero, mul_zero, Real.exp_zero, one_mul] at h
    change (d : ℝ) * matrixOperatorNorm (recurrenceTest p (obsGrand M hs e' y ω) 1) *
      matrixOperatorNorm B ≤ _
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
      (matrixOperatorNorm_nonneg _)).trans_eq (by ring)
  intro _ i i₀ B
  let : Finite (pairCells d n L' i.1) := finite_pairCells i.1
  let : Finite (pairCells d n L' i₀.1) := finite_pairCells i₀.1
  have hA := recurrence_grandCellAvg_map M hγ hcstar hM hR he he' hs i (hF B)
  have hB := recurrence_grandCellAvg_map M hγ hcstar hM hR he he' hs i₀ (hF B)
  have himap := hA.2.2.trans hB.2.2.symm
  change cellAvg _ (fun y ↦ ∫ ω, F B (grandCell M hs (i := i) y ω) ∂M.P.toMeasure) =
    cellAvg _ (fun y ↦ ∫ ω, F B (grandCell M hs (i := i₀) y ω) ∂M.P.toMeasure)
  rw [← recurrence_integral_cellAvg (fun y ↦ hInt i y B),
    ← recurrence_integral_cellAvg (fun y ↦ hInt i₀ y B)]
  have hi := congrArg (fun μ : Measure ℝ ↦ ∫ x : ℝ, x ∂μ) himap
  have hid (μ : Measure ℝ) : AEStronglyMeasurable (fun x : ℝ ↦ x) μ :=
    continuous_id.aestronglyMeasurable
  rw [integral_map hA.1 (hid _), integral_map hB.1 (hid _)] at hi
  exact hi

/-- Pairing the identity test with the expected slopes gives the scalar mean term. -/
theorem recurrence_linear_identity
    (M : ABKModel d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 256) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1)
    {p : ℝ} (hp : 2 ≤ p) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (hS : let _ := neZero_of_model M; structureFunction M n e e' p L' < ⊤)
    (K : pairIndex d n L' L m → Mat d)
    (hK : (Nat.card (pairIndex d n L' L m) : ℝ)⁻¹ • (∑ᶠ i, K i) =
      meanSlope M hs • (1 : Mat d)) :
    let _ := neZero_of_model M
    pairCellAvg (fun i y ↦
      ∫ ω, matInner (recurrenceTest p (obsGrand M hs e' y ω) 1) (K i) ∂M.P.toMeasure) =
      meanSlope M hs * (structureFunction M n e e' p L').toReal := by
  let : NeZero d := neZero_of_model M
  have hG (i : pairIndex d n L' L m) := recurrence_grand_moments M hγ hcstar hM hR he he' hp hs hS i
  have hobs (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) : AEMeasurable (obsGrand M hs e' y)
      M.P.toMeasure := by
    have hc : Continuous (fun Q : Mat d ↦ matVecMul (matTranspose Q) e') := by
      unfold matVecMul matTranspose
      fun_prop
    refine (hc.measurable.comp (Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ ?_)).aemeasurable
    exact measurable_cellMatrix M.nu_pos hs.1 y.2 a b
  exact recurrence_family_linear_identity hp (fun i y ↦ obsGrand M hs e' y) hobs
    (fun i ↦ (hG i).1) (fun i ↦ (hG i).2)
    (recurrence_grand_linear_test M hγ hcstar hM hR he he' hp hs hS) K hK

end AnomalousScaling.Proof
