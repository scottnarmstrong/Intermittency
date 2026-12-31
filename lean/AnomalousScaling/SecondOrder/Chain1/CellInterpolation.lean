module

public import AnomalousScaling.Frozen.Defs.pairCellAvg
import AnomalousScaling.SecondOrder.Chain1.Interpolation
import AnomalousScaling.Proof.Recurrence.Sampling

/-!
# Hölder's inequality on the cell average

The cell index is given normalized counting measure in the interpolation step at
AZ `sections/11-second-order.tex:209`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

/-- Weighted interpolation on the probability law of the environment and a uniform cell. -/
theorem so_pair_mixed_bound_of_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {n L' L m : ℤ}
    (X A B : Ω → ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → ℝ)
    (hX : ∀ i y, AEMeasurable (fun ω ↦ X ω i y) μ)
    (hA : ∀ i y, AEMeasurable (fun ω ↦ A ω i y) μ)
    (hB : ∀ i y, AEMeasurable (fun ω ↦ B ω i y) μ)
    (hX₀ : ∀ ω i y, 0 ≤ X ω i y) (hA₀ : ∀ ω i y, 0 ≤ A ω i y) (hB₀ : ∀ ω i y, 0 ≤ B ω i y)
    {p q γ C : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p) (hγ : 0 ≤ γ) (hrange : p ^ 2 * γ ≤ 1) (hC : 1 ≤ C)
    {S : ℝ≥0∞}
    (hη : (∫⁻ ω, ENNReal.ofReal (pairCellAvg (fun i y ↦ X ω i y ^ p * A ω i y ^ p)) ∂μ) ≤
      ENNReal.ofReal C * S)
    (hR : (∫⁻ ω, ENNReal.ofReal (pairCellAvg (fun i y ↦ X ω i y ^ p * B ω i y ^ p)) ∂μ) ≤
      2 * ENNReal.ofReal (C ^ (3 : ℕ) * p * γ) ^ p * S) :
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg (fun i y ↦ X ω i y ^ p * A ω i y ^ (p - q) * B ω i y ^ q)) ∂μ) ≤
      ENNReal.ofReal (2 * C ^ (4 : ℕ) * Real.sqrt (q * γ)) ^ q * S := by
  classical
  let ι := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
  let : Fintype ι := @Fintype.ofFinite _ (Proof.finite_pairCellSigma d n L' L m)
  let μ' : Measure (Ω × ι) := Proof.recurrenceCellLaw μ
  let X' (z : Ω × ι) := ENNReal.ofReal (X z.1 z.2.1 z.2.2)
  let A' (z : Ω × ι) := ENNReal.ofReal (A z.1 z.2.1 z.2.2)
  let B' (z : Ω × ι) := ENNReal.ofReal (B z.1 z.2.1 z.2.2)
  have hcX : AEMeasurable X' μ' :=
    Proof.recurrence_aemeasurable_prod fun i ↦ (hX i.1 i.2).ennreal_ofReal
  have hcA : AEMeasurable A' μ' :=
    Proof.recurrence_aemeasurable_prod fun i ↦ (hA i.1 i.2).ennreal_ofReal
  have hcB : AEMeasurable B' μ' :=
    Proof.recurrence_aemeasurable_prod fun i ↦ (hB i.1 i.2).ennreal_ofReal
  have hp₀ : 0 ≤ p := zero_le_one.trans (hq.trans hqp)
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  have hpq := sub_nonneg.2 hqp
  have hη' : (∫⁻ z, X' z ^ p * A' z ^ p ∂μ') ≤ ENNReal.ofReal C * S := by
    refine le_trans (le_of_eq ?_) hη
    rw [Proof.recurrence_lintegral_pairCellAvg (f := fun z ↦ X z.1 z.2.1 z.2.2 ^ p *
          A z.1 z.2.1 z.2.2 ^ p) (fun i ↦ ((hX i.1 i.2).pow_const p).mul ((hA i.1 i.2).pow_const p))
      (fun z ↦ mul_nonneg (Real.rpow_nonneg (hX₀ _ _ _) _) (Real.rpow_nonneg (hA₀ _ _ _) _))]
    exact lintegral_congr fun z ↦ by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hX₀ _ _ _) _)]
      simp only [X', A', ENNReal.ofReal_rpow_of_nonneg (hX₀ _ _ _) hp₀,
        ENNReal.ofReal_rpow_of_nonneg (hA₀ _ _ _) hp₀]
  have hR' : (∫⁻ z, X' z ^ p * B' z ^ p ∂μ') ≤ 2 * ENNReal.ofReal (C ^ (3 : ℕ) * p * γ) ^ p * S := by
    refine le_trans (le_of_eq ?_) hR
    rw [Proof.recurrence_lintegral_pairCellAvg (f := fun z ↦ X z.1 z.2.1 z.2.2 ^ p *
          B z.1 z.2.1 z.2.2 ^ p) (fun i ↦ ((hX i.1 i.2).pow_const p).mul ((hB i.1 i.2).pow_const p))
      (fun z ↦ mul_nonneg (Real.rpow_nonneg (hX₀ _ _ _) _) (Real.rpow_nonneg (hB₀ _ _ _) _))]
    exact lintegral_congr fun z ↦ by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hX₀ _ _ _) _)]
      simp only [X', B', ENNReal.ofReal_rpow_of_nonneg (hX₀ _ _ _) hp₀,
        ENNReal.ofReal_rpow_of_nonneg (hB₀ _ _ _) hp₀]
  refine Eq.trans_le ?_ (so_mixed_bound_of_moments hcX hcA hcB hq hqp hγ hrange hC hη' hR')
  rw [Proof.recurrence_lintegral_pairCellAvg (f := fun z ↦ X z.1 z.2.1 z.2.2 ^ p *
        A z.1 z.2.1 z.2.2 ^ (p - q) * B z.1 z.2.1 z.2.2 ^ q)
    (fun i ↦ (((hX i.1 i.2).pow_const p).mul ((hA i.1 i.2).pow_const (p - q))).mul
      ((hB i.1 i.2).pow_const q))
    (fun z ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (hX₀ _ _ _) _)
      (Real.rpow_nonneg (hA₀ _ _ _) _)) (Real.rpow_nonneg (hB₀ _ _ _) _))]
  exact lintegral_congr fun z ↦ by
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (hX₀ _ _ _) _) (Real.rpow_nonneg (hA₀ _ _ _) _)),
      ENNReal.ofReal_mul (Real.rpow_nonneg (hX₀ _ _ _) _)]
    simp only [X', A', B', ENNReal.ofReal_rpow_of_nonneg (hX₀ _ _ _) hp₀,
      ENNReal.ofReal_rpow_of_nonneg (hA₀ _ _ _) hpq, ENNReal.ofReal_rpow_of_nonneg (hB₀ _ _ _) hq₀]

end AnomalousScaling.SecondOrder
