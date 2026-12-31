module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import AZCondensed.Fresh.Sums2.Moments

/-! # Independent sums of symmetric random variables

The scalar estimates are assembled from the log-sum and moment-sum results.
For matrices, the scalar moment bound is applied to each coordinate and
Minkowski's inequality recombines the coordinates in the operator norm.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open scoped ENNReal Matrix.Norms.L2Operator

namespace AZCondensed.Fresh.ShellSums

universe u v

/-- Equation (4.2). The two estimates for independent symmetric scalar sums hold with a common
numerical constant. -/
theorem exists_independent_sum_bounds :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type u} {ι : Type v} [MeasurableSpace Ω] [Fintype ι]
        {μ : Measure Ω} [IsProbabilityMeasure μ]
        (X : ι → Ω → ℝ) (b : ι → ℝ)
        (_ : iIndepFun X μ)
        (_ : ∀ i, IdentDistrib (X i) (fun ω ↦ -X i ω) μ μ)
        (_ : ∀ i (q : ℝ), 1 ≤ q → Integrable (fun ω ↦ |X i ω| ^ q) μ ∧
          (∫ ω, |X i ω| ^ q ∂μ) ^ (1 / q) ≤ b i * Real.sqrt q),
        (∀ (q : ℝ), 1 ≤ q →
          Integrable (fun ω ↦ |∑ i, X i ω| ^ q) μ ∧
          (∫ ω, |∑ i, X i ω| ^ q ∂μ) ^ (1 / q) ≤
            C * Real.sqrt q * Real.sqrt (∑ i, b i ^ 2)) ∧
        Integrable (fun ω ↦ Real.exp (∑ i, X i ω)) μ ∧
          |Real.log (∫ ω, Real.exp (∑ i, X i ω) ∂μ) -
            (∑ i, ∫ ω, X i ω ^ 2 ∂μ) / 2| ≤ C * ∑ i, b i ^ 4 := by
  obtain ⟨C, hC, hmoment⟩ := Sums2.exists_integral_abs_sum_rpow_le.{u, v}
  refine ⟨max C 4, hC.trans_le (le_max_left ..), ?_⟩
  intro Ω ι _ _ μ _ X b hind hs hm
  refine ⟨fun q hq ↦ ?_, ?_⟩
  · obtain ⟨hi, hle⟩ := hmoment X b hind hs hm q hq
    exact ⟨hi, hle.trans (by gcongr; exact le_max_left ..)⟩
  · obtain ⟨hi, hle⟩ := Sums2.abs_log_integral_exp_sum_sub_half_second_moment_le X b hind hs hm
    exact ⟨hi, hle.trans (mul_le_mul_of_nonneg_right (le_max_right ..)
      (Finset.sum_nonneg fun i _ ↦ by positivity))⟩

/-- Lemma 4.1 (matrix extension). For independent symmetric square matrices, the moment estimate of
the sum holds in Euclidean operator norm with a constant depending only on dimension. -/
theorem exists_integral_matrixOperatorNorm_sum_rpow_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type u} {ι : Type v} [MeasurableSpace Ω] [Fintype ι]
        {μ : Measure Ω} [IsProbabilityMeasure μ]
        (X : ι → Ω → Mat d) (b : ι → ℝ)
        (_ : iIndepFun X μ)
        (_ : ∀ i, IdentDistrib (X i) (fun ω ↦ -X i ω) μ μ)
        (_ : ∀ i (q : ℝ), 1 ≤ q → Integrable (fun ω ↦ matrixOperatorNorm (X i ω) ^ q) μ ∧
          (∫ ω, matrixOperatorNorm (X i ω) ^ q ∂μ) ^ (1 / q) ≤ b i * Real.sqrt q)
        (q : ℝ), 1 ≤ q →
        Integrable (fun ω ↦ matrixOperatorNorm (∑ i, X i ω) ^ q) μ ∧
          (∫ ω, matrixOperatorNorm (∑ i, X i ω) ^ q ∂μ) ^ (1 / q) ≤
            C * Real.sqrt q * Real.sqrt (∑ i, b i ^ 2) := by
  obtain ⟨C, hC, hscalar⟩ := exists_independent_sum_bounds.{u, v}
  refine ⟨((d : ℝ) ^ 2 + 1) * C, by positivity, ?_⟩
  intro Ω ι _ _ μ _ X b hind hs hm q hq
  classical
  let p := ENNReal.ofReal q
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hp0 : p ≠ 0 := by simp [p, hq0]
  have hpt : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hpr : p.toReal = q := ENNReal.toReal_ofReal hq0.le
  have hp1 : 1 ≤ p := by simpa [p] using ENNReal.ofReal_le_ofReal hq
  let Y (a : Fin d × Fin d) (i : ι) (ω : Ω) : ℝ := X i ω a.1 a.2
  have hev (a : Fin d × Fin d) : Measurable (fun A : Mat d ↦ A a.1 a.2) :=
    (measurable_pi_apply a.2).comp (measurable_pi_apply a.1)
  have hy (a : Fin d × Fin d) (i : ι) : AEMeasurable (Y a i) μ :=
    (hev a).comp_aemeasurable (hs i).aemeasurable_fst
  have hybound (a : Fin d × Fin d) (i : ι) (r : ℝ) (hr : 1 ≤ r) :
      Integrable (fun ω ↦ |Y a i ω| ^ r) μ ∧
        (∫ ω, |Y a i ω| ^ r ∂μ) ^ (1 / r) ≤ b i * Real.sqrt r := by
    obtain ⟨hi, hle⟩ := hm i r hr
    have hptwise (ω : Ω) : |Y a i ω| ^ r ≤ matrixOperatorNorm (X i ω) ^ r :=
      Real.rpow_le_rpow (abs_nonneg _) (abs_entry_le_matrixOperatorNorm _ _ _)
        (zero_le_one.trans hr)
    have hyi : Integrable (fun ω ↦ |Y a i ω| ^ r) μ :=
      hi.mono' ((Real.continuous_rpow_const (zero_le_one.trans hr)).comp_aestronglyMeasurable
        (hy a i).aestronglyMeasurable.norm) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hptwise ω)
    refine ⟨hyi, ?_⟩
    exact (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (integral_mono hyi hi hptwise) (by positivity)).trans hle
  let Z (a : Fin d × Fin d) (ω : Ω) : ℝ := ∑ i, Y a i ω
  have hz (a : Fin d × Fin d) : AEMeasurable (Z a) μ :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ hy a i
  have hZ (a : Fin d × Fin d) : MemLp (Z a) p μ ∧
      lpNorm (Z a) p μ ≤ C * Real.sqrt q * Real.sqrt (∑ i, b i ^ 2) := by
    obtain ⟨hi, hle⟩ := (hscalar (Y a) b
      (hind.comp (fun _ A ↦ A a.1 a.2) fun _ ↦ hev a)
      (fun i ↦ (hs i).comp (hev a)) (hybound a)).1 q hq
    refine ⟨(integrable_norm_rpow_iff (hz a).aestronglyMeasurable hp0 hpt).1 ?_, ?_⟩
    · simpa only [Real.norm_eq_abs, hpr] using hi
    · rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hpt (hz a).aestronglyMeasurable,
        hpr, ← one_div]
      simpa only [Real.norm_eq_abs, Z] using hle
  let : BorelSpace (Mat d) := ⟨BorelSpace.measurable_eq (α := Fin d → Fin d → ℝ)⟩
  let S (ω : Ω) : Mat d := ∑ i, X i ω
  have hS : AEMeasurable S μ := Finset.aemeasurable_fun_sum _ fun i _ ↦ (hs i).aemeasurable_fst
  let U (ω : Ω) : ℝ := matrixOperatorNorm (S ω)
  have hU : AEMeasurable U μ := by
    simpa only [U, matrixOperatorNorm_eq_l2_opNorm] using hS.norm
  let V (a : Fin d × Fin d) (ω : Ω) : ℝ := |Z a ω|
  have hV (a : Fin d × Fin d) : MemLp (V a) p μ := (hZ a).1.norm
  have hdom (ω : Ω) : ‖U ω‖ ≤ ∑ a, V a ω := by
    rw [Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)]
    simp only [V, Z, Y, S, ← Matrix.sum_apply]
    rw [Fintype.sum_prod_type]
    exact (matrixOperatorNorm_le_matrixFrobeniusNorm _).trans
      (matrixFrobeniusNorm_le_sum_abs_entries _)
  have hUm : MemLp U p μ := (memLp_finsetSum _ fun a _ ↦ hV a).mono'
    hU.aestronglyMeasurable (.of_forall hdom)
  have hnorm (ω : Ω) : ‖U ω‖ = matrixOperatorNorm (S ω) :=
    Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)
  refine ⟨by simpa only [hpr, hnorm] using hUm.integrable_norm_rpow hp0 hpt, ?_⟩
  have heq : lpNorm U p μ = (∫ ω, matrixOperatorNorm (S ω) ^ q ∂μ) ^ (1 / q) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hpt hU.aestronglyMeasurable, hpr, ← one_div]
    simp only [hnorm]
  change (∫ ω, matrixOperatorNorm (S ω) ^ q ∂μ) ^ (1 / q) ≤ _
  rw [← heq]
  calc
    _ ≤ lpNorm (fun ω ↦ ∑ a, V a ω) p μ :=
      lpNorm_mono_real (memLp_finsetSum _ fun a _ ↦ hV a) hdom
    _ ≤ ∑ a, lpNorm (V a) p μ := by
      have he : (∑ a, V a) = (fun ω ↦ ∑ a, V a ω) := by
        funext ω
        exact Finset.sum_apply ω _ _
      rw [← he]
      exact lpNorm_sum_le (s := Finset.univ) (fun a _ ↦ hV a) hp1
    _ ≤ ∑ _a : Fin d × Fin d, C * Real.sqrt q * Real.sqrt (∑ i, b i ^ 2) := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      simpa only [V, lpNorm_fun_abs (hz a).aestronglyMeasurable] using (hZ a).2
    _ = (d : ℝ) ^ 2 * C * Real.sqrt q * Real.sqrt (∑ i, b i ^ 2) := by
      simp [Fintype.card_prod, pow_two, mul_assoc]
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right zero_le_one

end AZCondensed.Fresh.ShellSums
