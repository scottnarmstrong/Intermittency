module

public import AnomalousScaling.SecondOrder.Chain23.Slope
public import AnomalousScaling.SecondOrder.Chain23.CrudeFactor
public import AnomalousScaling.SecondOrder.Chain23.Term
import AnomalousScaling.SecondOrder.Chain23.Bounds
import AnomalousScaling.SecondOrder.Chain23.Holder
import AnomalousScaling.SecondOrder.Chain23.TermMeasurable
import AnomalousScaling.Proof.Recurrence.Sampling
import Mathlib.Tactic.Linarith

/-!
# The two bounds on (e.so.term)

The conditional and unconditional estimates for the chain variables in
AZ `sections/11-second-order.tex:217-247`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.FirstOrder
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

/-- Steps 2 and 3 of the induction, with the previous mixed moments and the
coarse-slope majorant supplied at the current chain level, for any factors `A` and `R` of the
shells up to `k₀` and up to `k`. -/
theorem so_chain_term_of_measurable {d : ℕ} [NeZero d] (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M)
    {n k₀ k l L' L m : ℤ} (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l)
    (hT : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (hk : k ≤ L') (top s : ℕ)
    {p q C C' : ℝ} (hγ : 0 < γ) (hq : 1 ≤ q) (hqp : q ≤ p) (hC' : 1 ≤ C')
    (P : ℝ≥0∞) :
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    let μ := completedLaw M
    let ν : Measure I := (Nat.card I : ℝ≥0∞)⁻¹ • Measure.count
    let F (z : I) (ω : ℤ → ShellField d) := matrixOperatorNorm (soFresh M hs.1 hs.2.1 z.2.1 ω)
    let U (z : I) (ω : ℤ → ShellField d) := ENNReal.ofReal (soUpsilon M hT z.1 top s ω)
    let S (ω : ℤ → ShellField d) (z : I) := ENNReal.ofReal (matrixOperatorNorm (so_chain_slope M hs z.2.1 ω))
    let W (ω : ℤ → ShellField d) (z : I) := U z ω ^ p * ENNReal.ofReal (Real.exp ((p - q) * F z ω))
    ∀ (A R : (ℤ → ShellField d) → I → ℝ≥0∞) (Z : I → (ℤ → ShellField d) → ℝ≥0∞),
    (∀ i, Measurable[sigmaLE M k₀ Set.univ] (fun ω ↦ A ω i)) →
    (∀ i, Measurable[Block.blkShellSigma M (Set.Iic k)] (fun ω ↦ R ω i)) →
    (∀ i, Measurable[sigmaLE M k₀ Set.univ] (Z i)) →
    (∀ i, Measurable[sigmaIoc M L' m] (U i)) →
    (∀ i, (∫⁻ ω, U i ω ^ (4 * p) ∂μ) ≤ ENNReal.ofReal C') →
    (∀ i, (∫⁻ ω, U i ω ^ (2 * p) ∂μ) ≤ ENNReal.ofReal C') →
    (∀ i, (∫⁻ ω, ENNReal.ofReal (Real.exp (4 * (p - q) * F i ω)) ∂μ) ≤ ENNReal.ofReal C') →
    (∀ i t, 1 ≤ t → t ≤ p →
      @foCondNorm _ (completedSigma M) (sigmaLE M k₀ Set.univ) μ (4 * t) (fun ω ↦ S ω i)
        ≤ᵐ[μ] fun ω ↦ ENNReal.ofReal (C' * Real.sqrt (t * γ)) * Z i ω) →
    (∀ t ∈ Set.Icc (0 : ℝ) (2 * p), (∫⁻ i, (∫⁻ ω, A ω i ^ p * Z i ω ^ t ∂μ) ∂ν) ≤ ENNReal.ofReal C' ^ t * P) →
    ((∫⁻ i, (∫⁻ ω, ENNReal.ofReal (Real.exp (2 * p * F i ω)) * R ω i ^ p ∂μ) ∂ν) ≤
      ENNReal.ofReal (C' * Real.sqrt (p * γ)) ^ p * P) →
    (∀ t ∈ Set.Icc (0 : ℝ) p, (∫⁻ i, (∫⁻ ω, A ω i ^ (p - t) * R ω i ^ t ∂μ) ∂ν) ≤
      ENNReal.ofReal (C * Real.sqrt (max t 1 * γ)) ^ t * P) →
    ∀ u ∈ Set.Icc (0 : ℝ) (p - q),
      (∫⁻ i, (∫⁻ ω, W ω i * A ω i ^ (p - u) * R ω i ^ u * S ω i ^ q ∂μ) ∂ν) ≤
        ENNReal.ofReal C' * ENNReal.ofReal (C' ^ (2 : ℕ) * Real.sqrt (q * γ)) ^ q *
        (if u ≤ p / 2 then ENNReal.ofReal (C * Real.sqrt (max (2 * u) 1 * γ)) ^ u
          else ENNReal.ofReal (2 * C' * Real.sqrt (p * γ)) ^ u) * P := by
  classical
  intro I μ ν F U S W A R Z hA hRk hZ hU hU₄ hU₂ hF₄ hScond hZA hcrude hIH u hu
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  let : Fintype I := @Fintype.ofFinite I (Proof.finite_pairCellSigma d n L' L m)
  have hp := zero_lt_one.trans_le (hq.trans hqp)
  have hq₀ := zero_lt_one.trans_le hq
  have hC₁ := ENNReal.one_le_ofReal.2 hC'
  have hG := sigmaLE_le_completedSigma M k₀ Set.univ
  have hmeas (i : I) := so_chain_slope_factors_measurable M hM hrot hs i.2.1 (p - q)
  have hR (i : I) : AEMeasurable (fun ω ↦ R ω i) μ :=
    ((hRk i).mono (completion_le_completedSigma M (shellsSigma_le_pi (Set.Iic k))) le_rfl).aemeasurable
  have hS (i : I) : AEMeasurable (fun ω ↦ S ω i) μ := (hmeas i).1.aemeasurable
  have hV (i : I) : Measurable[sigmaIoc M k₀ k] (fun ω ↦ ENNReal.ofReal (Real.exp ((p - q) * F i ω))) :=
    (hmeas i).2
  have hW (i : I) : AEMeasurable (fun ω ↦ W ω i) μ :=
    (((hU i).mono (completion_le_completedSigma M (shellsSigma_le_pi (Set.Ioc L' m))) le_rfl).pow_const p |>.mul
      ((hV i).mono (completion_le_completedSigma M (shellsSigma_le_pi (Set.Ioc k₀ k))) le_rfl)).aemeasurable
  by_cases hu' : u ≤ p / 2
  · rw [ite_eq_left hu']
    have hWc (i : I) : @foCondNorm _ (completedSigma M) (sigmaLE M k₀ Set.univ) μ 4
        (fun ω ↦ W ω i) ≤ᵐ[μ] fun _ ↦ ENNReal.ofReal C' := by
      refine so_chain_cond_weight_le M hs.2.1 hk (hT.2.1.trans hT.2.2)
        ((hU i).pow_const p) (hV i) hC₁ ?_ ?_
      · simpa only [← ENNReal.rpow_mul, mul_comm p] using hU₄ i
      · have he (ω : ℤ → ShellField d) :
            ENNReal.ofReal (Real.exp ((p - q) * F i ω)) ^ (4 : ℝ) =
              ENNReal.ofReal (Real.exp (4 * (p - q) * F i ω)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by norm_num), ← Real.exp_mul]
          congr 2
          ring
        simpa only [he] using hF₄ i
    have H := so_cell_small_power_bound (μ := μ) (A := fun z ↦ A z.1 z.2) (W := fun z ↦ W z.1 z.2)
      (R := fun z ↦ R z.1 z.2) (S := fun z ↦ S z.1 z.2) (Z := fun z ↦ Z z.2 z.1)
      hG hA hW hR hS hq₀ hu.1 (show 2 * u ≤ p by linarith only [hu']) hZ hWc
      (fun i ↦ hScond i q hq hqp)
      (hZA (2 * q) ⟨by linarith only [hq], by linarith only [hqp]⟩)
      (hIH (2 * u) ⟨by linarith only [hu.1], by linarith only [hu']⟩)
    have hK : ENNReal.ofReal C' * ENNReal.ofReal (C' * Real.sqrt (q * γ)) =
        ENNReal.ofReal (C' ^ (2 : ℕ) * Real.sqrt (q * γ)) := by
      rw [← ENNReal.ofReal_mul (zero_le_one.trans hC')]
      congr 1
      ring
    rw [hK] at H
    exact (le_of_eq (lintegral_congr fun _ ↦ lintegral_congr fun _ ↦ by ac_rfl)).trans H
  · rw [ite_eq_right hu']
    have hu₂ : p / 2 < u := lt_of_not_ge hu'
    have hpu : 0 < p - u := by linarith only [hu.2, hq]
    let t := q * p / (p - u)
    have ht : 0 < t := div_pos (mul_pos hq₀ hp) hpu
    have htp : t ≤ p := (div_le_iff₀ hpu).2 (by
      nlinarith only [mul_le_mul_of_nonneg_right (show q ≤ p - u by linarith only [hu.2]) hp.le])
    have hU₁ (i : I) (ω : ℤ → ShellField d) : 1 ≤ U i ω := by
      dsimp [U, soUpsilon]
      split
      · rw [ENNReal.ofReal_one]
      · exact ENNReal.one_le_ofReal.2 (Real.one_le_exp
          (add_nonneg (mul_nonneg two_pos.le (matrixOperatorNorm_nonneg _)) (matrixOperatorNorm_nonneg _)))
    have h₁ : (∫⁻ i, (∫⁻ ω, W ω i ^ (p / u) * R ω i ^ p ∂μ) ∂ν) ≤
        ENNReal.ofReal C' * ENNReal.ofReal (C' * Real.sqrt (p * γ)) ^ p * P := by
      have hfactor (i : I) : (∫⁻ ω, W ω i ^ (p / u) * R ω i ^ p ∂μ) ≤
          ENNReal.ofReal C' * ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * p * F i ω)) * R ω i ^ p ∂μ :=
        so_chain_crude_factor_of_measurable M hs.1 hs.2.1 hk i.2.1 (hRk i) (hU i) (hU₁ i) hp hq₀.le hqp hu₂ (hU₂ i)
      refine (lintegral_mono hfactor).trans ?_
      rw [lintegral_const_mul _ (measurable_of_countable _), mul_assoc]
      exact mul_le_mul' le_rfl hcrude
    have h₂ : (∫⁻ i, (∫⁻ ω, A ω i ^ p * S ω i ^ t ∂μ) ∂ν) ≤
        ENNReal.ofReal (C' ^ (2 : ℕ) * Real.sqrt (p * γ)) ^ t * P := by
      refine (lintegral_mono fun i ↦ so_lintegral_slope_power_le hG ((hA i).pow_const p)
        (hS i) (hZ i) ht (show t ≤ 4 * p by linarith only [htp, hp]) (hScond i p (hq.trans hqp) le_rfl)).trans ?_
      rw [lintegral_const_mul _ (measurable_of_countable _)]
      refine (mul_le_mul' le_rfl (hZA t ⟨ht.le, by linarith only [htp, hp]⟩)).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ ht.le,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ C' * Real.sqrt (p * γ))]
      congr 3
      ring
    have H := so_cell_large_power_bound (μ := μ) (A := fun z ↦ A z.1 z.2) (W := fun z ↦ W z.1 z.2)
      (R := fun z ↦ R z.1 z.2) (S := fun z ↦ S z.1 z.2)
      (fun i ↦ ((hA i).mono hG le_rfl).aemeasurable) hW hR hS hC' hγ hq₀ hu₂ hu.2 hp h₁ h₂
    exact (le_of_eq (lintegral_congr fun _ ↦ lintegral_congr fun _ ↦ by ac_rfl)).trans H

/-- Steps 2 and 3 of the induction for the cell vectors. -/
theorem so_chain_term_at_level {d : ℕ} [NeZero d] (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M)
    {n k₀ k l L' L m : ℤ} (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l)
    (hT : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (hk : k ≤ L') (e' : Vec d) (top s : ℕ)
    {p q C C' : ℝ} (hγ : 0 < γ) (hq : 1 ≤ q) (hqp : q ≤ p) (hC' : 1 ≤ C')
    (P : ℝ≥0∞) :
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    let μ := completedLaw M
    let ν : Measure I := (Nat.card I : ℝ≥0∞)⁻¹ • Measure.count
    let F (z : I) (ω : ℤ → ShellField d) := matrixOperatorNorm (soFresh M hs.1 hs.2.1 z.2.1 ω)
    let U (z : I) (ω : ℤ → ShellField d) := ENNReal.ofReal (soUpsilon M hT z.1 top s ω)
    let A (ω : ℤ → ShellField d) (z : I) := ENNReal.ofReal (vecNorm (soEta M hs.1 e' z.2.1 ω))
    let R (ω : ℤ → ShellField d) (z : I) := ENNReal.ofReal (vecNorm (soRem M hs.1 hs.2.1 e' z.2.1 ω))
    let S (ω : ℤ → ShellField d) (z : I) := ENNReal.ofReal (matrixOperatorNorm (so_chain_slope M hs z.2.1 ω))
    let W (ω : ℤ → ShellField d) (z : I) := U z ω ^ p * ENNReal.ofReal (Real.exp ((p - q) * F z ω))
    ∀ Z : I → (ℤ → ShellField d) → ℝ≥0∞,
    (∀ i, Measurable[sigmaLE M k₀ Set.univ] (Z i)) →
    (∀ i, Measurable[sigmaIoc M L' m] (U i)) →
    (∀ i, (∫⁻ ω, U i ω ^ (4 * p) ∂μ) ≤ ENNReal.ofReal C') →
    (∀ i, (∫⁻ ω, U i ω ^ (2 * p) ∂μ) ≤ ENNReal.ofReal C') →
    (∀ i, (∫⁻ ω, ENNReal.ofReal (Real.exp (4 * (p - q) * F i ω)) ∂μ) ≤ ENNReal.ofReal C') →
    (∀ i t, 1 ≤ t → t ≤ p →
      @foCondNorm _ (completedSigma M) (sigmaLE M k₀ Set.univ) μ (4 * t) (fun ω ↦ S ω i)
        ≤ᵐ[μ] fun ω ↦ ENNReal.ofReal (C' * Real.sqrt (t * γ)) * Z i ω) →
    (∀ t ∈ Set.Icc (0 : ℝ) (2 * p), (∫⁻ i, (∫⁻ ω, A ω i ^ p * Z i ω ^ t ∂μ) ∂ν) ≤ ENNReal.ofReal C' ^ t * P) →
    ((∫⁻ i, (∫⁻ ω, ENNReal.ofReal (Real.exp (2 * p * F i ω)) * R ω i ^ p ∂μ) ∂ν) ≤
      ENNReal.ofReal (C' * Real.sqrt (p * γ)) ^ p * P) →
    (∀ t ∈ Set.Icc (0 : ℝ) p, (∫⁻ i, (∫⁻ ω, A ω i ^ (p - t) * R ω i ^ t ∂μ) ∂ν) ≤
      ENNReal.ofReal (C * Real.sqrt (max t 1 * γ)) ^ t * P) →
    ∀ u ∈ Set.Icc (0 : ℝ) (p - q),
      (∫⁻ i, (∫⁻ ω, W ω i * A ω i ^ (p - u) * R ω i ^ u * S ω i ^ q ∂μ) ∂ν) ≤
        ENNReal.ofReal C' * ENNReal.ofReal (C' ^ (2 : ℕ) * Real.sqrt (q * γ)) ^ q *
        (if u ≤ p / 2 then ENNReal.ofReal (C * Real.sqrt (max (2 * u) 1 * γ)) ^ u
          else ENNReal.ofReal (2 * C' * Real.sqrt (p * γ)) ^ u) * P := by
  intro I μ ν F U A R S W Z
  exact so_chain_term_of_measurable M hM hrot hs hT hk top s hγ hq hqp hC' P A R Z
    (fun i ↦ so_eta_norm_measurable M hs.1 e' i.2.1)
    (fun i ↦ so_chain_rem_norm_measurable M hs.1 hs.2.1 e' i.2.1)

end AnomalousScaling.SecondOrder
