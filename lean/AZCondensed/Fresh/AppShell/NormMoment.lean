module

public import AZCondensed.Frozen.Defs.IsShellModel
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Passing from entrywise moments to Euclidean matrix operator moments. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ}

theorem shell_matrix_operator_moment_of_entries {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} (hp : 1 ≤ p) {T : Ω → Mat d} (hT : Measurable T)
    {B : ℝ}
    (h : ∀ i k, MemLp (fun w ↦ T w i k) p μ ∧
      eLpNorm (fun w ↦ T w i k) p μ ≤ ENNReal.ofReal B) :
    MemLp (fun w ↦ matrixOperatorNorm (T w)) p μ ∧
      eLpNorm (fun w ↦ matrixOperatorNorm (T w)) p μ ≤ ENNReal.ofReal ((d : ℝ) ^ 2 * B) := by
  let Y (i k : Fin d) (w : Ω) := |T w i k|
  have hY (i k : Fin d) : MemLp (Y i k) p μ ∧ eLpNorm (Y i k) p μ ≤ ENNReal.ofReal B := by
    obtain ⟨hm, hb⟩ := h i k
    refine ⟨hm.norm, ?_⟩
    simpa only [Y, ← Real.norm_eq_abs, eLpNorm_norm _ hm.aestronglyMeasurable] using hb
  have hsum : MemLp (∑ i : Fin d, ∑ k : Fin d, Y i k) p μ :=
    memLp_finsetSum' _ fun i _ ↦ memLp_finsetSum' _ fun k _ ↦ (hY i k).1
  have hXm : AEStronglyMeasurable (fun w ↦ matrixOperatorNorm (T w)) μ :=
    (ShellField.continuous_matrixOperatorNorm.measurable.comp hT).aestronglyMeasurable
  have hXb (w : Ω) : ‖matrixOperatorNorm (T w)‖ ≤ (∑ i : Fin d, ∑ k : Fin d, Y i k) w := by
    simp only [Y, Finset.sum_apply, Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)]
    simpa only [matrixOperatorNorm_zero, zero_add, Matrix.zero_apply, sub_zero] using
      matrixOperatorNorm_le_matrixOperatorNorm_add_sum_abs_sub_entries (T w) 0
  refine ⟨hsum.mono' hXm (.of_forall hXb), (eLpNorm_mono_real hXm hXb).trans ?_⟩
  calc
    _ ≤ ∑ i : Fin d, ∑ k : Fin d, eLpNorm (Y i k) p μ :=
      (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun _ _ ↦ eLpNorm_sum_le hp)
    _ ≤ ∑ _i : Fin d, ∑ _k : Fin d, ENNReal.ofReal B :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ (hY i k).2
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
      congr 1
      ring

theorem shell_matrix_operator_smul (c : ℝ) (A : Mat d) :
    matrixOperatorNorm (c • A) = |c| * matrixOperatorNorm A := by
  simp only [matrixOperatorNorm, map_smul, norm_smul, Real.norm_eq_abs]

end AZCondensed
