module

public import IntermittentField.Signed.Ninth.Cont
import IntermittentField.Signed.Conv.Meas
import IntermittentField.Inviscid.Cells.Mean

/-!
# Measurability of `ω ↦ ⟨Φ, 𝟙_{A_*} J^ν_0 e eᵀ⟩`

`sections/07-inviscid.tex:290-296`. The pairing of `cnlim_L` is a finite sum of integrals `∫_D f (J^ν_0)_{ik}` with
bounded measurable weights `e_k e_j 𝟙_{A_*} Φ_{ij}`, each measurable in `ω` by `sgconv_measurable_integral`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The pairing of `𝟙_{A_*} ∂_i u^ν_0[e_k]` with a bounded continuous function is a measurable function of `ω`. -/
theorem cnlim_measurable_col [NeZero d] (ν : {v : ℝ // 0 < v}) (k i : Fin d)
    {Ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hΨ : Continuous Ψ) {B : ℝ} (hB : ∀ x, |Ψ x| ≤ B) :
    Measurable fun ω : ℤ → ShellField d ↦ ∫ x : EuclideanSpace ℝ (Fin d),
      Ψ x * (cube (0 : Vec d) (-2)).indicator (fun y ↦ cnlim_col ν ω k y i) (WithLp.ofLp x) := by
  have hA := (cube_isDomain (0 : Vec d) (-2)).1.measurableSet
  have hΨ' : Measurable fun y : Vec d ↦ Ψ (WithLp.toLp 2 y) :=
    (hΨ.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous).measurable
  have key : ∀ ω : ℤ → ShellField d, ∫ x : EuclideanSpace ℝ (Fin d),
      Ψ x * (cube (0 : Vec d) (-2)).indicator (fun y ↦ cnlim_col ν ω k y i) (WithLp.ofLp x) =
      ∫ y in cube (0 : Vec d) 0, (cube (0 : Vec d) (-2)).indicator (fun y ↦ Ψ (WithLp.toLp 2 y)) y *
        gradMatrix ν.2 0 ω y i k := fun ω ↦ by
    have e1 : ∀ x : EuclideanSpace ℝ (Fin d),
        Ψ x * (cube (0 : Vec d) (-2)).indicator (fun y ↦ cnlim_col ν ω k y i) (WithLp.ofLp x) =
        (cube (0 : Vec d) 0).indicator ((cube (0 : Vec d) (-2)).indicator
          (fun y ↦ cnlim_col ν ω k y i)) (WithLp.ofLp x) * Ψ x := fun x ↦ by
      by_cases hx : WithLp.ofLp x ∈ cube (0 : Vec d) (-2)
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (ivcells_cube_two_subset hx),
          Set.indicator_of_mem hx, mul_comm]
      · simp [Set.indicator_of_notMem hx]
    simp only [e1]
    rw [sgrep_integral_indicator_mul]
    refine setIntegral_congr_fun (cube_isDomain (d := d) 0 0).1.measurableSet fun y _ ↦ ?_
    by_cases hy : y ∈ cube (0 : Vec d) (-2)
    · simp only [Set.indicator_of_mem hy, cnlim_col]
      ring
    · simp [Set.indicator_of_notMem hy]
  simp only [key]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine sgconv_measurable_integral ν.2 (memLp_top_of_bound (hΨ'.indicator hA).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun y ↦ ?_)) i k
  by_cases hy : y ∈ cube (0 : Vec d) (-2)
  · simpa [Set.indicator_of_mem hy] using hB (WithLp.toLp 2 y)
  · simpa [Set.indicator_of_notMem hy] using hB0

/-- The pairing of the field `cnlim_F` with a continuous function is a combination of column pairings. -/
theorem cnlim_integral_entry [NeZero d] (e : Vec d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (i j : Fin d) {Ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hΨ : Continuous Ψ) :
    ∫ x, Ψ x * cnlim_F e ν ω x i j = ∑ k, (e k * e j) * ∫ x : EuclideanSpace ℝ (Fin d),
      Ψ x * (cube (0 : Vec d) (-2)).indicator (fun y ↦ cnlim_col ν ω k y i) (WithLp.ofLp x) := by
  have e1 : ∀ x : EuclideanSpace ℝ (Fin d), Ψ x * cnlim_F e ν ω x i j =
      ∑ k, (e k * e j) * (Ψ x * (cube (0 : Vec d) (-2)).indicator (fun y ↦ cnlim_col ν ω k y i)
        (WithLp.ofLp x)) := fun x ↦ by
    rw [cnlim_F_apply]
    by_cases hx : WithLp.ofLp x ∈ cube (0 : Vec d) (-2)
    · simp only [Set.indicator_of_mem hx, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    · simp [Set.indicator_of_notMem hx]
  simp only [e1]
  rw [integral_finsetSum _ fun k _ ↦ (cnlim_integrable_col ν ω k i hΨ).const_mul _]
  exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _

/-- **Measurability**: `ω ↦ ⟨Φ, 𝟙_{A_*} J^ν_0 e eᵀ⟩` is measurable for every matrix test function `Φ`. -/
theorem cnlim_measurable_L [NeZero d] (e : Vec d) (ν : {v : ℝ // 0 < v}) (Φ : CnTest d) :
    Measurable fun ω : ℤ → ShellField d ↦ cnlim_L e ν ω Φ := by
  simp only [cnlim_L_eq_integral]
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  simp only [cnlim_integral_entry e ν _ i j (Φ i j).continuous]
  refine Finset.measurable_sum _ fun k _ ↦ Measurable.const_mul ?_ _
  obtain ⟨B, hB⟩ := (Φ i j).hasCompactSupport.exists_bound_of_continuous (Φ i j).continuous
  exact cnlim_measurable_col ν k i (Φ i j).continuous (B := B) fun x ↦ by simpa using hB x

end IntermittentField
