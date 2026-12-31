module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import AnomalousScaling.Block.Start.Defect
import AnomalousScaling.Proof.Recurrence.Observations
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Comparing cell moment averages

AZ, Section 14, line 197. A bound for the average double moment suffices for the error in the
original moment.
-/

public section

open MeasureTheory Homogenization
open scoped ENNReal BigOperators

namespace AnomalousScaling

open Block Proof

private theorem inc_cellAvg_expect {d : ℕ} {S : Set (Fin d → ℤ)} [Fintype S] (f : S → ℝ) :
    cellAvg S f = 𝔼 i, f i := by
  rw [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, Finset.expect,
    Finset.card_univ, NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast, div_eq_inv_mul]

/-- Integrability of a larger positive moment implies integrability of a
smaller positive moment on a finite measure space. -/
private theorem inc_integrable_norm_rpow_of_le {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    {X : Ω → E} (hX : AEStronglyMeasurable X μ) (hXq : Integrable (fun ω ↦ ‖X ω‖ ^ q) μ) :
    Integrable (fun ω ↦ ‖X ω‖ ^ p) μ := by
  refine ((integrable_const (1 : ℝ)).add hXq).mono'
    (hX.norm.aemeasurable.pow_const _).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Pi.add_apply]
  by_cases h : 1 ≤ ‖X ω‖
  · exact (Real.rpow_le_rpow_of_exponent_le h hpq).trans (le_add_of_nonneg_left zero_le_one)
  · exact (Real.rpow_le_one (norm_nonneg _) (le_of_not_ge h) hp).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))

/-- The first-scale real-moment estimate, averaged over a finite set of cells.
The input for the reference family is the moment bound at order twice as large. -/
theorem inc_average_power_defect {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set (Fin d → ℤ)} [Finite S] [Nonempty S] {p u A : ℝ}
    (hp : 2 ≤ p) (hu : 0 ≤ u) (hA : 0 ≤ A) (hsmall : 4 * Real.exp 1 * p * u ≤ 1 / 2)
    {X Y : S → Ω → E} (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hY : ∀ i, AEStronglyMeasurable (Y i) μ)
    (hX2p : (∫⁻ ω, ENNReal.ofReal (cellAvg S (fun i ↦ ‖X i ω‖ ^ (2 * p))) ∂μ) ≤ ENNReal.ofReal A)
    (hYq : ∀ i q, 2 ≤ q → q ≤ 16 * p →
      eLpNorm (fun ω ↦ ‖Y i ω‖) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (u * Real.sqrt q)) :
    let F := fun ω ↦ cellAvg S (fun i ↦ ‖X i ω + Y i ω‖ ^ p)
    let G := fun ω ↦ cellAvg S (fun i ↦ ‖X i ω‖ ^ p)
    Integrable F μ ∧ Integrable G μ ∧
      |(∫ ω, F ω ∂μ) - ∫ ω, G ω ∂μ| ≤ 4 * Real.exp 1 * Real.sqrt (1 + A) * p * u := by
  classical
  intro F G
  let : Fintype S := Fintype.ofFinite S
  let P (i : S) (ω : Ω) := ‖X i ω‖ ^ (2 * p)
  let a (i : S) := ∫ ω, P i ω ∂μ
  let T (i : S) ω := ‖X i ω + Y i ω‖ ^ p
  let U (i : S) ω := ‖X i ω‖ ^ p
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hP₀ (i : S) (ω : Ω) : 0 ≤ P i ω := Real.rpow_nonneg (norm_nonneg _) _
  have hPi (i : S) : Integrable (P i) μ :=
    recurrence_integrable_of_cellAvg (fun i ↦ (hX i).norm.aemeasurable.pow_const _)
      (fun ω i ↦ hP₀ i ω) (hX2p.trans_lt ENNReal.ofReal_lt_top) i
  have ha (i : S) : 0 ≤ a i := integral_nonneg (hP₀ i)
  have hXp (i : S) : Integrable (U i) μ :=
    inc_integrable_norm_rpow_of_le hp0 (by linarith only [hp]) (hX i) (hPi i)
  have hcell (i : S) : Integrable (T i) μ ∧
      |(∫ ω, T i ω ∂μ) - ∫ ω, U i ω ∂μ| ≤ 4 * Real.exp 1 * Real.sqrt (1 + a i) * p * u := by
    refine firstScales_integral_defect hp hu (ha i) hsmall (hX i) (hY i) (hXp i) ?_ (hYq i)
    exact (ofReal_integral_eq_lintegral_ofReal (hPi i) (ae_of_all _ (hP₀ i))).symm.le
  have hcell₂ : Integrable (fun ω ↦ cellAvg S (fun i ↦ P i ω)) μ :=
    recurrence_integrable_cellAvg hPi
  have havg₂ : cellAvg S a ≤ A := by
    rw [← recurrence_integral_cellAvg hPi]
    apply (ENNReal.ofReal_le_ofReal_iff hA).1
    rw [ofReal_integral_eq_lintegral_ofReal hcell₂ (ae_of_all _ fun ω ↦
      div_nonneg (finsum_nonneg (fun i ↦ hP₀ i ω)) (Nat.cast_nonneg _))]
    exact hX2p
  refine ⟨recurrence_integrable_cellAvg (fun i ↦ (hcell i).1), recurrence_integrable_cellAvg hXp, ?_⟩
  let D := fun i ↦ (∫ ω, T i ω ∂μ) - ∫ ω, U i ω ∂μ
  let B := fun i ↦ Real.sqrt (1 + a i)
  have hB (i : S) : 0 ≤ B i := Real.sqrt_nonneg _
  have hsqrt : (𝔼 i, B i) ≤ Real.sqrt (1 + A) := by
    apply (sq_le_sq₀ (Finset.expect_nonneg (fun i _ ↦ hB i)) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (by positivity)]
    have h := Finset.expect_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ B (fun _ ↦ 1)
    simp only [mul_one, one_pow, Fintype.expect_const, B,
      fun i : S ↦ Real.sq_sqrt (show 0 ≤ 1 + a i by positivity)] at h
    rw [Finset.expect_add_distrib, Fintype.expect_const] at h
    rw [inc_cellAvg_expect] at havg₂
    exact h.trans (add_le_add_right havg₂ _)
  rw [recurrence_integral_cellAvg (fun i ↦ (hcell i).1), recurrence_integral_cellAvg hXp]
  simp only [inc_cellAvg_expect, ← Finset.expect_sub_distrib]
  calc
    _ ≤ 𝔼 i, |D i| := Finset.abs_expect_le _ D
    _ ≤ 𝔼 i, (4 * Real.exp 1 * p * u) * B i := by
      exact Finset.expect_le_expect (fun i _ ↦ (hcell i).2.trans_eq (by dsimp only [B]; ring))
    _ = (4 * Real.exp 1 * p * u) * 𝔼 i, B i := (Finset.mul_expect ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsqrt (by positivity)).trans_eq (by ring)

end AnomalousScaling
