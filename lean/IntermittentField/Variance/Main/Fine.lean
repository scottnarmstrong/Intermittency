module

public import IntermittentField.Variance.Main.Child
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import AnomalousScaling.Frozen.Defs.sigmaIoc
import IntermittentField.Variance.Main.Basic
import IntermittentField.Variance.Main.Cond
import IntermittentField.Variance.Fresh.Geometry
import IntermittentField.Block.Objects.Measurable
import IntermittentField.Genealogy.Descent.Average
import AnomalousScaling.Block.Block.Shells
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.Prelim.Pullback.Independence
import AnomalousScaling.Prelim.Pullback.Measurable

/-! # The conditional variance given the fresh matrices (`06-genealogy.tex:180`)

Given the shells of scales above `k + 2` (which determine the fresh matrices `𝐓_I`), the cell matrices of
children at distance at least `√d 3^{k+2}` are independent, and every child has few neighbours, so the
conditional variance of `Z₁` is at most `4 S² K`, where `K` bounds the proportion of neighbours.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

theorem crvar2_measurable_avg {n k : ℤ} (w : (Fin d → ℤ) → ℝ) {ψ : Mat d → ℝ}
    (hψ : Measurable ψ) (I : Fin d → ℤ) :
    Measurable fun p : (cellIndex d n k → Mat d) × Mat d ↦ crvar2Avg n k w ψ I p.1 p.2 := by
  have := (finite_cellIndex d n k).to_subtype
  have := Fintype.ofFinite (cellIndex d n k)
  have hmul : Measurable fun q : Mat d × Mat d ↦ q.1 * (1 + q.2) := by
    refine Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ ?_
    simp only [Matrix.mul_apply, Matrix.add_apply]
    fun_prop
  unfold crvar2Avg cellAvg
  simp only [finsum_eq_sum_of_fintype]
  refine Measurable.div_const (Finset.measurable_sum _ fun r _ ↦ ?_) _
  have hf : Measurable fun p : (cellIndex d n k → Mat d) × Mat d ↦ (p.1 r, p.2) :=
    ((measurable_pi_apply r).comp measurable_fst).prodMk measurable_snd
  exact measurable_const.mul (hψ.comp (hmul.comp hf))

theorem crvar2_abs_avg_le {n k : ℤ} {w : (Fin d → ℤ) → ℝ} (hw : ∀ y, |w y| ≤ 1) {ψ : Mat d → ℝ}
    {S : ℝ} (hS : ∀ A, |ψ A| ≤ S) (I : Fin d → ℤ) (U : cellIndex d n k → Mat d) (a : Mat d) :
    |crvar2Avg n k w ψ I U a| ≤ S := by
  refine crvar2_abs_cellAvg_le (finite_cellIndex d n k) ((abs_nonneg _).trans (hS 0)) fun r ↦ ?_
  rw [abs_mul]
  calc |w (crvar2Fine n k I r)| * |ψ (U r * (1 + a))| ≤ 1 * S :=
        mul_le_mul (hw _) (hS _) (abs_nonneg _) zero_le_one
    _ = S := one_mul S

theorem crvar2_aemeasurable_cell (M : ABKModel d) [NeZero d] {n k : ℤ} (hnk : n ≤ k)
    (I : Fin d → ℤ) : AEMeasurable (crvar2Cell M n k I) M.P.toMeasure := by
  refine aemeasurable_pi_iff.2 fun r ↦ ?_
  exact gndesc_aemeasurable_cubeMatrix M (k + 2) _
    (cube_isDomain _ _).1.measurableSet (crvar2_cell_subset hnk I r.2)

theorem crvar2_aemeasurable_avg (M : ABKModel d) [NeZero d] {n k : ℤ} (hnk : n ≤ k)
    (w : (Fin d → ℤ) → ℝ) {ψ : Mat d → ℝ} (hψ : Measurable ψ) (I : Fin d → ℤ) {A : (ℤ → ShellField d) → Mat d}
    (hA : AEMeasurable A M.P.toMeasure) :
    AEMeasurable (fun ω ↦ crvar2Avg n k w ψ I (crvar2Cell M n k I ω) (A ω)) M.P.toMeasure := by
  have hp : AEMeasurable (fun ω ↦ (crvar2Cell M n k I ω, A ω)) M.P.toMeasure :=
    (crvar2_aemeasurable_cell M hnk I).prodMk hA
  have := (crvar2_measurable_avg (n := n) (k := k) w hψ I).comp_aemeasurable hp
  exact this.congr (Filter.Eventually.of_forall fun ω ↦ rfl)


theorem crvar2_measurable_cell_sigmaLE (M : ABKModel d) [NeZero d] {n k : ℤ} (hnk : n ≤ k)
    (I : Fin d → ℤ) :
    Measurable[sigmaLE M (k + 2) (cube (latticePt k I) (k + 2))] (crvar2Cell M n k I) :=
  @measurable_pi_iff _ _ _ (sigmaLE M (k + 2) (cube (latticePt k I) (k + 2))) _ _ |>.2 fun r ↦
    bkobj_measurable_cubeMatrix_sigmaLE M (k + 2) _ (cube_isDomain _ _).1.measurableSet
      (crvar2_cell_subset hnk I r.2)


end IntermittentField
