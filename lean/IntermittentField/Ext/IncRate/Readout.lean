module

public import IntermittentField.Ext.IncRate.RemainderMoment
public import IntermittentField.Frozen.Defs.cubeMatrix
public import AnomalousScaling.Frozen.Defs.cellAvg
import IntermittentField.Ext.IncRate.Weighted
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Exponents.Oscillation.Limit
import IntermittentField.Genealogy.Descent.OneBlock
import AnomalousScaling.Ext.Range.Block
import AnomalousScaling.TwoLevel.Window.Objects
import AnomalousScaling.Fresh.Vector.Moments
import AnomalousScaling.Proof.Recurrence.BlockMeasurable

/-!
# Weighted comparison on the cells of a block

Use the counting law of the pair carrier to apply weighted Hölder and
Minkowski, and recover the physical cell average in (11.34).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Block AnomalousScaling.Proof
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- A lower bound (a) for the normalized weighted norm of the main term
and an upper bound (b) for the normalized weighted norm of the error give
a lower bound (a-b) for the projected cell moment. -/
theorem incrate_block_readout (M : ABKModel d) {γ cstar : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 256)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    {e v : Vec d} (he : vecNorm e = 1) (hv : vecNorm v = 1) {p : ℝ} (hp : 2 ≤ p)
    {n L' L : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ 0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let _ := neZero_of_model M
    let S := structureFunction M n e v p L'
    0 < S → S < ⊤ →
    ENNReal.ofReal (a ^ 2) * S ≤ ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦
      vecNorm (obsGrand M hs v y ω) ^ (p - 2) *
        vecDot (obsGrand M hs v y ω) (matVecMul (laggedFactor M hs i ω) e) ^ 2) ∂M.P.toMeasure →
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦
      vecNorm (obsGrand M hs v y ω) ^ (p - 2) *
        (vecDot (obsGrand M hs v y ω) (matVecMul (laggedFactor M hs i ω) e) -
          vecDot v (matVecMul (parentCell M hs y ω) e)) ^ 2) ∂M.P.toMeasure) ≤
      ENNReal.ofReal (b ^ 2) * S →
    ENNReal.ofReal (a - b) * S ^ (1 / p) ≤
      (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (-2)) fun y ↦
        |vecDot v (matVecMul (cubeMatrix M.nu_pos 0 0 (cube (latticePt n y) n) ω) e)| ^ p)
          ∂M.P.toMeasure) ^ (1 / p) := by
  intro _ S hS₀ hS hmain hrem
  let : MeasurableSpace.CountablyGenerated (Mat d) :=
    inferInstanceAs (MeasurableSpace.CountablyGenerated (Fin d → Fin d → ℝ))
  let I := pairIndex d n L' L 0
  let ι := Σ i : I, pairCells d n L' i.1
  let Ω := ℤ → ShellField d
  let : Fintype ι := @Fintype.ofFinite ι (finite_pairCellSigma d n L' L 0)
  let μ : Measure (Ω × ι) := recurrenceCellLaw M.P.toMeasure
  let η (z : Ω × ι) := vecNorm (obsGrand M hs v z.2.2 z.1)
  let G (z : Ω × ι) := vecDot (obsGrand M hs v z.2.2 z.1) (matVecMul (laggedFactor M hs z.2.1 z.1) e)
  let X (z : Ω × ι) := vecDot v (matVecMul (parentCell M hs z.2.2 z.1) e)
  have hη (iy : ι) : AEMeasurable (obsGrand M hs v iy.2) M.P.toMeasure :=
    recurrence_aemeasurable_transposeMul (recurrence_measurable_grandCell M hs iy.2).aemeasurable aemeasurable_const
  have hηm (iy : ι) : AEMeasurable (fun ω ↦ η (ω, iy)) M.P.toMeasure :=
    Fresh.Vector.continuous_euclideanVecNorm.measurable.comp_aemeasurable (hη iy)
  have hGm (iy : ι) : AEMeasurable (fun ω ↦ G (ω, iy)) M.P.toMeasure := by
    have H : Continuous (fun z : Vec d × Mat d ↦ vecDot z.1 (matVecMul z.2 e)) := by
      unfold vecDot matVecMul
      fun_prop
    exact H.measurable.comp_aemeasurable ((hη iy).prodMk
      (recurrence_aemeasurable_sigmaIoc (block_factors_indep_past M hs iy.1).2.1))
  have hXm (iy : ι) : AEMeasurable (fun ω ↦ X (ω, iy)) M.P.toMeasure :=
    (exosc_continuous_vecDot_mulVec v e).measurable.comp_aemeasurable
      (recurrence_measurable_parentCell M hs iy.2).aemeasurable
  have hη₀ (z : Ω × ι) : 0 ≤ η z := vecNorm_nonneg _
  have hηp := recurrence_lintegral_pairCellAvg (f := fun z ↦ η z ^ p)
    (fun iy ↦ (hηm iy).pow_const _) (fun z ↦ Real.rpow_nonneg (hη₀ z) p)
  rw [incrate_grand_mass M hγ hcstar hM hR he hv hp hs hS] at hηp
  have hMain := recurrence_lintegral_pairCellAvg (f := fun z ↦ η z ^ (p - 2) * G z ^ 2)
    (fun iy ↦ ((hηm iy).pow_const _).mul ((hGm iy).pow_const _))
    (fun z ↦ mul_nonneg (Real.rpow_nonneg (hη₀ z) _) (sq_nonneg _))
  have hRem := recurrence_lintegral_pairCellAvg (f := fun z ↦ η z ^ (p - 2) * (G z - X z) ^ 2)
    (fun iy ↦ ((hηm iy).pow_const _).mul (((hGm iy).sub (hXm iy)).pow_const _))
    (fun z ↦ mul_nonneg (Real.rpow_nonneg (hη₀ z) _) (sq_nonneg _))
  have hL := incrate_weighted_lower hp (recurrence_aemeasurable_prod hηm)
    (recurrence_aemeasurable_prod hXm)
    (recurrence_aemeasurable_prod fun iy ↦ (hGm iy).sub (hXm iy)) hη₀ ha hb
    (hηp ▸ hS₀.ne') (hηp ▸ hS.ne)
    (hMain ▸ hηp ▸ hmain) (hRem ▸ hηp ▸ hrem)
    (fun z ↦ (congrArg abs (show G z = X z + (G z - X z) by ring)).le.trans (abs_add_le ..))
  rw [← hηp, ← recurrence_lintegral_pairCellAvg (f := fun z ↦ |X z| ^ p)
    (fun iy ↦ (continuous_abs.measurable.comp_aemeasurable (hXm iy)).pow_const _) (fun z ↦ Real.rpow_nonneg (abs_nonneg _) p)] at hL
  refine hL.trans_eq ?_
  congr 1
  refine lintegral_congr fun ω ↦ congrArg ENNReal.ofReal ?_
  let f (y : cellIndex d n ((0 : ℤ) - 2)) : ℝ :=
    |vecDot v (matVecMul (cubeMatrix M.nu_pos 0 0 (cube (latticePt n y) n) ω) e)| ^ p
  change _ = cellAvg _ f
  rw [← pairCellAvg_reindex hs f]
  apply congrArg (@pairCellAvg d n L' L 0)
  funext i y
  have hval := pairCellEquiv_apply_val hs ⟨i, y⟩
  let yy : cellIndex d n (-2) := ⟨y.1, hval ▸ (pairCellEquiv hs ⟨i, y⟩).2⟩
  have hyy : pairCellEquiv hs ⟨i, y⟩ = yy := Subtype.ext hval
  have hEq := cubeMatrix_eq_cellMatrix M.nu_pos (by omega : n + 2 ≤ (0 : ℤ))
    (z := 0) (z' := y.1) (by simpa only [sub_zero, zero_sub] using yy.2) ω
  rw [TwoLevel.latticePt_zero] at hEq
  change |vecDot v (matVecMul (parentCell M hs y ω) e)| ^ p =
    |vecDot v (matVecMul (cubeMatrix M.nu_pos 0 0 (cube (latticePt n (pairCellEquiv hs ⟨i, y⟩)) n) ω) e)| ^ p
  rw [hyy, hEq]
  rfl

end IntermittentField
