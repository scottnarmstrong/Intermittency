module

public import AnomalousScaling.FirstOrder.OneShellA.Main
public import AnomalousScaling.Frozen.Defs.meanSlope
import AnomalousScaling.FirstOrder.OneShellA.Sign
import AnomalousScaling.Root.Defs.Expansion
import AnomalousScaling.Proof.Recurrence.Cells
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Expectations of the coarse slope

The integrability and upper bound in AZ Theorem 3.15, from the conditional mean estimate
of Proposition 3.16(a) (source `sections/13-first-order.tex:509`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.FirstOrder

/-- The expected slope in each pair has norm at most `C γ h⁴`, also bounding the finite
supremum in Theorem 3.15. -/
theorem coarse_slope_expectation_bound (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → γ ≤ 1 / 256 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m,
      (∀ i, Integrable (coarseSlope M hs i) M.P.toMeasure) ∧
      (⨆ i : pairIndex d n L' L m,
        matrixOperatorNorm (∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure)) ≤
        C * γ * blockLength κ γ ^ 4 := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨J₁, H⟩ := fo_oneShell_a d hd cstar hcstar κ hκ
  refine ⟨J₁, fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  obtain ⟨C, γ₀, hγ₀, H⟩ := H J j J₀ hJ hj hJ₀
  refine ⟨max C 0, γ₀, hγ₀, fun γ hγ hγle hγ256 M hM hR n r b hb m L L' hm hL hL' hs ↦ ?_⟩
  have H := H γ hγ hγle hγ256 M hM hR n r b hb m L L' hm hL hL' hs
  let μ := M.P.toMeasure
  let ν := completedLaw M
  have htrim : ν.trim (pi_le_completedSigma M) = μ := Measure.ext fun t ht ↦ by
    rw [trim_measurableSet_eq _ ht]
    rfl
  have hInt (i : pairIndex d n L' L m) :
      Integrable (coarseSlope M hs i) μ ∧ ∫ ω, coarseSlope M hs i ω ∂μ =
        ∫ ω, condSlope M hs i ω ∂ν := by
    have hg := Measurable.stronglyMeasurable (β := Fin d → Fin d → ℝ)
      (measurable_osaG M hs i m)
    have he : osaG M hs i m =ᵐ[μ] coarseSlope M hs i := osaG_top_ae M hs i
    have hec : osaG M hs i m =ᵐ[ν] coarseSlope M hs i :=
      ae_iff.2 (ae_iff.1 he)
    have hgc := (H i).1.congr hec.symm
    refine ⟨(htrim ▸ hgc.trim (pi_le_completedSigma M) hg).congr he, ?_⟩
    calc
      _ = ∫ ω, osaG M hs i m ω ∂μ := integral_congr_ae (Filter.EventuallyEq.symm he)
      _ = ∫ ω, osaG M hs i m ω ∂ν := by
        have h := integral_trim (pi_le_completedSigma M) (μ := ν) hg
        rw [htrim] at h
        exact h.symm
      _ = ∫ ω, coarseSlope M hs i ω ∂ν := integral_congr_ae hec
      _ = _ := (integral_condExp (sigmaLE_le_completedSigma M _ _)).symm
  refine ⟨fun i ↦ (hInt i).1, ?_⟩
  refine Real.iSup_le (fun i ↦ ?_) (by positivity)
  rw [(hInt i).2]
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  let E := EuclideanSpace ℝ (Fin d)
  let T : Mat d →L[ℝ] (E →L[ℝ] E) :=
    Matrix.toEuclideanCLM.toAlgEquiv.toLinearEquiv.toLinearMap.toContinuousLinearMap
  have hT (A : Mat d) : ‖T A‖ = matrixOperatorNorm A := rfl
  have hX : Integrable (condSlope M hs i) ν := integrable_condExp
  have hY := T.integrable_comp hX
  have hbound : eLpNorm (fun ω ↦ matrixOperatorNorm (condSlope M hs i ω)) 2 ν ≤
      ENNReal.ofReal (max C 0 * γ * blockLength κ γ ^ 4) :=
    (H i).2.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
  have hY1 : eLpNorm (fun ω ↦ T (condSlope M hs i ω)) 1 ν ≤
      ENNReal.ofReal (max C 0 * γ * blockLength κ γ ^ 4) := calc
    _ = eLpNorm (fun ω ↦ ‖T (condSlope M hs i ω)‖) 1 ν :=
      (eLpNorm_norm _ hY.aestronglyMeasurable).symm
    _ = eLpNorm (fun ω ↦ matrixOperatorNorm (condSlope M hs i ω)) 1 ν := rfl
    _ ≤ _ := (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans hbound
  calc
    _ = ‖T (∫ ω, condSlope M hs i ω ∂ν)‖ := (hT _).symm
    _ = ‖∫ ω, T (condSlope M hs i ω) ∂ν‖ :=
      congrArg norm (T.integral_comp_comm hX).symm
    _ ≤ ∫ ω, ‖T (condSlope M hs i ω)‖ ∂ν := norm_integral_le_integral_norm _
    _ = (eLpNorm (fun ω ↦ T (condSlope M hs i ω)) 1 ν).toReal :=
      (integral_norm_eq_lintegral_enorm hY.aestronglyMeasurable).trans
        (congrArg ENNReal.toReal (eLpNorm_one_eq_lintegral_enorm hY.aestronglyMeasurable).symm)
    _ ≤ _ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hY1).trans_eq
      (ENNReal.toReal_ofReal (by positivity))

/-- The normalized trace of the averaged expectations is bounded by the largest expected
slope norm, as in Theorem 3.15. -/
theorem abs_meanSlope_le_iSup {d : ℕ} (M : ABKModel d) {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) :
    |meanSlope M hs| ≤ ⨆ i : pairIndex d n L' L m,
      matrixOperatorNorm (∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure) := by
  classical
  let I := pairIndex d n L' L m
  let : Fintype I := @Fintype.ofFinite I (AnomalousScaling.Proof.finite_pairIndex d n L' L m)
  let A (i : I) := ∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure
  let K := ⨆ i : I, matrixOperatorNorm (A i)
  have hK (i : I) : matrixOperatorNorm (A i) ≤ K :=
    le_ciSup (f := fun k : I ↦ matrixOperatorNorm (A k)) (Set.finite_range _).bddAbove i
  have hK0 : 0 ≤ K := Real.iSup_nonneg fun _ ↦ matrixOperatorNorm_nonneg _
  have htrace (i : I) : |Matrix.trace (A i)| ≤ (d : ℝ) * K :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun k _ ↦ (abs_entry_le_matrixOperatorNorm (A i) k k).trans (hK i)).trans_eq
        (by simp))
  change |(d : ℝ)⁻¹ * Matrix.trace ((Nat.card I : ℝ)⁻¹ • ∑ᶠ i, A i)| ≤ K
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, Matrix.trace_smul, Matrix.trace_sum,
    smul_eq_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d : ℝ)⁻¹),
    abs_of_nonneg (by positivity : 0 ≤ (Fintype.card I : ℝ)⁻¹)]
  calc
    _ ≤ (d : ℝ)⁻¹ * ((Fintype.card I : ℝ)⁻¹ * ∑ i, |Matrix.trace (A i)|) := by
      gcongr
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (d : ℝ)⁻¹ * ((Fintype.card I : ℝ)⁻¹ * ((Fintype.card I : ℝ) * ((d : ℝ) * K))) := by
      gcongr
      calc
        _ ≤ ∑ _ : I, (d : ℝ) * K :=
          Finset.sum_le_sum fun i _ ↦ htrace i
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ K := by
      by_cases hd : (d : ℝ) = 0
      · simpa only [hd, inv_zero, zero_mul] using hK0
      by_cases hi : (Fintype.card I : ℝ) = 0
      · simpa only [hi, inv_zero, zero_mul, mul_zero] using hK0
      rw [← mul_assoc ((Fintype.card I : ℝ)⁻¹), inv_mul_cancel₀ hi, one_mul,
        ← mul_assoc, inv_mul_cancel₀ hd, one_mul]

end AnomalousScaling.FirstOrder
