module

public import AnomalousScaling.SecondOrder.Chain23.Pair
public import AnomalousScaling.SecondOrder.Chain23.Shells
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.Proof.Recurrence.Sampling

/-!
# The bottom of the second-order chain

Lemma (l.so.crude)(a) gives the initial moment, with and without the
exponential weight, in AZ `sections/11-second-order.tex:183,239`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

/-- Average the pointwise bottom bound, retaining the exponential weight, for any
two families of vectors. -/
theorem so_base_average_of_vectors {d : ℕ} [NeZero d] (M : ABKModel d)
    {n k l L' L m : ℤ} (hk : n + 2 ≤ k) (hkl : k ≤ l)
    (v u : (Fin d → ℤ) → (ℤ → ShellField d) → Vec d)
    (hv : ∀ y, Measurable[completedSigma M] (fun ω ↦ ENNReal.ofReal (vecNorm (v y ω))))
    (hu : ∀ y, Measurable[completedSigma M] (fun ω ↦ ENNReal.ofReal (vecNorm (u y ω))))
    {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) {B : ℝ≥0∞}
    (hB : ∀ i : (Σ i : pairIndex d n L' L m, pairCells d n L' i.1), (∫⁻ ω, ENNReal.ofReal
      (Real.exp (2 * p * matrixOperatorNorm (soFresh M hk hkl i.2.1 ω)) *
        vecNorm (v i.2.1 ω) ^ (p - q) * vecNorm (u i.2.1 ω) ^ q)
      ∂M.P.toMeasure) ≤ B) :
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    let ν : Measure I := (Nat.card I : ℝ≥0∞)⁻¹ • Measure.count
    (∫⁻ i, (∫⁻ ω, ENNReal.ofReal (Real.exp (2 * p * matrixOperatorNorm (soFresh M hk hkl i.2.1 ω))) *
      ENNReal.ofReal (vecNorm (v i.2.1 ω)) ^ (p - q) *
      ENNReal.ofReal (vecNorm (u i.2.1 ω)) ^ q ∂completedLaw M) ∂ν) ≤ B := by
  classical
  intro I ν
  let : Fintype I := @Fintype.ofFinite I (Proof.finite_pairCellSigma d n L' L m)
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  refine (lintegral_mono (g := fun _ ↦ B) (fun i ↦ ?_)).trans ?_
  · let r := fun ω ↦ ENNReal.ofReal (vecNorm (u i.2.1 ω))
    let a := fun ω ↦ ENNReal.ofReal (vecNorm (v i.2.1 ω))
    let f := fun ω ↦ ENNReal.ofReal (Real.exp (2 * p * matrixOperatorNorm (soFresh M hk hkl i.2.1 ω)))
    have hr : Measurable[completedSigma M] r := hu i.2.1
    have ha : Measurable[completedSigma M] a := hv i.2.1
    have hf' : Measurable[sigmaIoc M k l] f := by
      have h := ShellField.continuous_matrixOperatorNorm.measurable.comp
        (so_chain_fresh_measurable M hk hkl i.2.1)
      exact (Real.measurable_exp.comp (h.const_mul _)).ennreal_ofReal
    have hf := hf'.mono (completion_le_completedSigma M (shellsSigma_le_pi (Set.Ioc k l))) le_rfl
    change (∫⁻ ω, f ω * a ω ^ (p - q) * r ω ^ q ∂completedLaw M) ≤ B
    rw [so_lintegral_completedLaw M (f := fun ω ↦ f ω * a ω ^ (p - q) * r ω ^ q)
      (NullMeasurable.aemeasurable
      (((hf.mul (ha.pow_const (p - q))).mul (hr.pow_const q)) :
        Measurable[completedSigma M] fun ω ↦ f ω * a ω ^ (p - q) * r ω ^ q))]
    have h (ω : ℤ → ShellField d) : f ω * a ω ^ (p - q) * r ω ^ q =
        ENNReal.ofReal (Real.exp (2 * p * matrixOperatorNorm (soFresh M hk hkl i.2.1 ω)) *
          vecNorm (v i.2.1 ω) ^ (p - q) * vecNorm (u i.2.1 ω) ^ q) := by
      dsimp only [f, a, r]
      rw [ENNReal.ofReal_rpow_of_nonneg (vecNorm_nonneg _) (sub_nonneg.2 hqp),
        ENNReal.ofReal_rpow_of_nonneg (vecNorm_nonneg _) hq, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (vecNorm_nonneg _) _))]
    simp only [h]
    exact hB i
  · rw [lintegral_const]
    have hn : ν Set.univ ≤ 1 := by
      change ((Nat.card I : ℝ≥0∞)⁻¹ • Measure.count) Set.univ ≤ 1
      rw [Measure.smul_apply, smul_eq_mul, Measure.count_apply_finite Set.univ Set.finite_univ,
        Set.Finite.toFinset_univ, Finset.card_univ, Nat.card_eq_fintype_card]
      exact ENNReal.inv_mul_le_one _
    exact (mul_le_mul' le_rfl hn).trans_eq (mul_one B)

end AnomalousScaling.SecondOrder
