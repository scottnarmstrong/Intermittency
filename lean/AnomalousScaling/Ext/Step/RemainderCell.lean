module

public import AnomalousScaling.SecondOrder.Crude.CellBound
public import AnomalousScaling.SecondOrder.Chain1.Geometry
public import AnomalousScaling.Frozen.Defs.cellAvg
import AnomalousScaling.SecondOrder.Crude.Translate
import AnomalousScaling.SecondOrder.Slopes.Translate
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.SecondOrder.Chain1.Average
import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.Proof.Recurrence.Matrix

/-! # The residue-block remainder on a child window

Translate the parent of the two-level comparison to the origin and use its
size bound on the same cells that define the residue-block average.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.SecondOrder AnomalousScaling.TwoLevel
open AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.Step

/-- The order-`p` moment within a residue pair is bounded by the translated
two-level envelope, the fresh factor and the maximal observable of the grandchild. -/
theorem step_pair_remainder_cell_bound {d : ℕ} [NeZero d] (M : ABKModel d)
    (hrot : IsRotationInvariant M) {n k L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (hk : n + 2 ≤ k ∧ k ≤ L' ∧ L' ≤ L)
    (i : pairIndex d n L' L m) (Cδ : ℝ) (Y : (ℤ → ShellField d) → ℝ≥0∞)
    {e' : Vec d} (he' : vecNorm e' = 1) {p : ℝ} (hp : 1 ≤ p) :
    let j := so_chain_pair n k L' L hk i.1.2
    let ψ := envPull 1 (latticePt n i.1.1)
    (∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
      normalizedSize (sigmaBar M) Cδ L' (cube (latticePt n j.1.1) L') (twoW M hk j ω ξ)
        (twoG M n L' L j.1.1 ω ξ) ≤ Y ω * ENNReal.ofReal (vecNorm ξ)) →
    ∀ᵐ ω ∂M.P.toMeasure,
      ENNReal.ofReal (cellAvg (pairCells d n L' i.1) fun y ↦
        vecNorm (obsRemV M hs e' y ω) ^ p) ≤
      ENNReal.ofReal (Real.exp (matrixOperatorNorm (blockFresh M hs i ω))) ^ p *
        ((d : ℝ≥0∞) ^ (3 * p) *
          (Y (ψ ω) ^ p * maximalObservable (sigmaBar M) Cδ n e' p (childWindow hk j)
            (coeffField M.nu L' (ψ ω)))) := by
  intro j ψ hsize
  have hc : soCentre n L' i.1.2 = i.1.2 := by
    have hz : (0 : Fin d → ℤ) ∈ cellIndex d n (L' - 2) := so_zero_mem_cellIndex n _
    let y : pairCells d n L' i.1 := ⟨i.1.2, by
      change i.1.2 - i.1.2 ∈ cellIndex d n (L' - 2)
      rwa [sub_self]⟩
    exact (so_chain_grandchild_centres hs i y).1
  have hd : soCentre n L i.1.2 = i.1.1 :=
    soCentre_eq (hs.1.trans hs.2.1) i.2.1.1 i.2.2.2
  have hj : j.1.1 = i.1.2 - i.1.1 := by
    change soCentre n L' i.1.2 - soCentre n L i.1.2 = _
    rw [hc, hd]
  have hmp : MeasurePreserving ψ M.P.toMeasure M.P.toMeasure :=
    ⟨measurable_envPull _ _, map_envPull M hrot (one_mem _) _⟩
  have h := ae_iff.2 (hmp.quasiMeasurePreserving.preimage_null
    (ae_iff.1 (so_window_remainder_cell_bound M hk j Cδ Y he' hp hsize)))
  filter_upwards [h] with ω hω
  let R (y : pairCells d n L' i.1) := vecNorm (soRem M hs.1 hs.2.1 e' y.1 ω) ^ p
  let D := Real.exp (matrixOperatorNorm (blockFresh M hs i ω))
  have hmat : matrixOperatorNorm (1 + blockFresh M hs i ω) ≤ D := by
    have h := Proof.matrixOperatorNorm_le_exp_sub_one (1 + blockFresh M hs i ω)
    rw [show (1 + blockFresh M hs i ω) - 1 = blockFresh M hs i ω by abel] at h
    exact h
  have hvec (y : pairCells d n L' i.1) : vecNorm (obsRemV M hs e' y ω) ^ p ≤ D ^ p * R y := by
    rw [so_top]
    have h := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm
      (matTranspose (1 + blockFresh M hs i ω)) (soRem M hs.1 hs.2.1 e' y.1 ω)
    rw [Proof.matrixOperatorNorm_matTranspose] at h
    have hp0 : 0 ≤ p := zero_le_one.trans hp
    rw [← Real.mul_rpow (Real.exp_nonneg _) (vecNorm_nonneg _)]
    exact Real.rpow_le_rpow (vecNorm_nonneg _)
      (h.trans (mul_le_mul_of_nonneg_right hmat (vecNorm_nonneg _))) hp0
  let E := Proof.pairCellOffsetEquiv (d := d) (n := n) (L' := L') i.1
  have hrw (z : cellIndex d n (L' - 2)) :
      R (E.symm z) = vecNorm (soRem M (hk.1.trans hk.2.1) hk.2.2 e' (j.1.1 + z.1) (ψ ω)) ^ p := by
    have ht := soRem_translate M hs.1 hs.2.1 i.2.1.1 e' (j.1.1 + z.1) ω
    have hz : i.1.1 + (j.1.1 + z.1) = i.1.2 + z.1 := by rw [hj]; abel
    rw [hz] at ht
    exact congrArg (fun x ↦ vecNorm x ^ p) ht
  have havg : cellAvg (pairCells d n L' i.1) R =
      (∑ᶠ z ∈ cellIndex d n (L' - 2),
        vecNorm (soRem M (hk.1.trans hk.2.1) hk.2.2 e' (j.1.1 + z) (ψ ω)) ^ p) /
        (cellIndex d n (L' - 2)).ncard := by
    rw [cellAvg, ← finsum_comp_equiv (f := R) E.symm, Nat.card_congr E, Nat.card_coe_set_eq]
    simp only [← finsum_set_coe_eq_finsum_mem, hrw]
  have hle : cellAvg (pairCells d n L' i.1) (fun y ↦ vecNorm (obsRemV M hs e' y ω) ^ p) ≤
      cellAvg _ (fun y ↦ D ^ p * R y) := by
    classical
    let : Fintype (pairCells d n L' i.1) := @Fintype.ofFinite _ (Proof.finite_pairCells i.1)
    simp only [cellAvg, finsum_eq_sum_of_fintype]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ hvec y) (Nat.cast_nonneg _)
  refine (ENNReal.ofReal_le_ofReal hle).trans ?_
  rw [so_cellAvg_mul i.1, ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_nonneg _) _),
    ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (zero_le_one.trans hp), havg]
  exact mul_le_mul_right hω _

end AnomalousScaling.Step
