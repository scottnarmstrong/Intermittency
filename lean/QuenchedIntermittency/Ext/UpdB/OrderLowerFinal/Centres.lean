module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import QuenchedIntermittency.Frozen.Defs.lowCellMoment
import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Block.Decoupling.Reindex
import IntermittentField.Dissipation.Moments.Osc.Ancestors
import IntermittentField.Exponents.Quenched.Cells
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.Startup
import IntermittentField.Genealogy.Descent.Stationary
import IntermittentField.Inviscid.Cells.Structure

/-!
# The average over the centres of the small cubes

Section 11, Step 6h(6) (`12-order.tex:402`). The mean over the cells of `□_{-2}` is the average over the
centres `x₀ ∈ 3^{l-2}ℤ^d ∩ □_{-2}` of the means over the cells of `x₀ + □_{l-2}`. By stationarity the latter
are those of the cells of `□_{l-2}` for the solutions in `-x₀ + □_0`. So one of them is at most the mean over
all cells.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Proof IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.OrderLowerFinal

variable {d : ℕ}

private theorem lintegral_lowCellMoment [NeZero d] (M : ABKModel d) {n k : ℤ} (y : Vec d)
    (hy : cube 0 k ⊆ cube y 0) (hn : n ≤ k) (p : ℝ) (ζ : Vec d) :
    ∫⁻ ω, ENNReal.ofReal (lowCellMoment M.nu_pos 0 y n p (cube 0 k) ω ζ) ∂M.P.toMeasure =
      (Fintype.card (cellIndex d n k) : ℝ≥0∞)⁻¹ * ∑ z : cellIndex d n k,
        ∫⁻ ω, ENNReal.ofReal (vecNorm (matVecMul (cubeMatrix M.nu_pos 0 y
          (cube (latticePt n (z : Fin d → ℤ)) n) ω) ζ) ^ p) ∂M.P.toMeasure := by
  have hS : {z : Fin d → ℤ | latticePt n z ∈ cube (0 : Vec d) k} = cellIndex d n k := by
    ext z; exact ivcells_mem_cellIndex.symm
  have hc : Measurable fun B : Mat d ↦ vecNorm (matVecMul B ζ) ^ p := by
    have : Continuous fun B : Mat d ↦ vecNorm (matVecMul B ζ) := by
      unfold vecNorm matVecMul
      fun_prop
    exact this.measurable.pow_const p
  have h1 (ω : ℤ → ShellField d) : lowCellMoment M.nu_pos 0 y n p (cube 0 k) ω ζ =
      cellAvg (cellIndex d n k) fun z ↦ vecNorm (matVecMul (cubeMatrix M.nu_pos 0 y
        (cube (latticePt n z) n) ω) ζ) ^ p := by
    unfold lowCellMoment
    exact gndesc_cellAvg_congr_set hS fun z ↦ vecNorm (matVecMul (cubeMatrix M.nu_pos 0 y
      (cube (latticePt n z) n) ω) ζ) ^ p
  simp only [h1]
  rw [gndesc_lintegral_cellAvg (finite_cellIndex d n k), Nat.card_eq_fintype_card,
    finsum_eq_sum_of_fintype]
  · exact fun z ↦ hc.comp_aemeasurable (gndesc_aemeasurable_cubeMatrix M 0 y
      (cube_isDomain _ n).1.measurableSet ((quenched_cells_subset hn z.2).trans hy))
  · exact fun z ω ↦ Real.rpow_nonneg (norm_nonneg _) p

/-- **One of the centres** (`12-order.tex:402`). -/
theorem exists_centre_lintegral_le [NeZero d] (hd : 2 ≤ d) {cstar γ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hR : IsRotationInvariant M) {n k : ℤ} (hn : n ≤ k) (hk : k ≤ -2)
    (hy : ∀ u : Fin d → ℤ, latticePt k u ∈ cube (0 : Vec d) (-2) → cube 0 k ⊆ cube (-latticePt k u) 0)
    (p : ℝ) (ζ : Vec d) :
    ∃ u : Fin d → ℤ, latticePt k u ∈ cube (0 : Vec d) (-2) ∧
      ∫⁻ ω, ENNReal.ofReal (lowCellMoment M.nu_pos 0 (-latticePt k u) n p (cube 0 k) ω ζ)
          ∂M.P.toMeasure ≤
        ∫⁻ ω, ENNReal.ofReal (lowCellMoment M.nu_pos 0 0 n p (cube 0 (-2)) ω ζ) ∂M.P.toMeasure := by
  classical
  let f (z : Fin d → ℤ) : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (vecNorm (matVecMul (cubeMatrix M.nu_pos 0 0
    (cube (latticePt n z) n) ω) ζ) ^ p) ∂M.P.toMeasure
  let B := cellIndex d k (-2)
  let C := cellIndex d n k
  let D := cellIndex d n (-2)
  have hG : Measurable fun q : Mat d × Mat d ↦ ENNReal.ofReal (vecNorm (matVecMul q.1 ζ) ^ p) := by
    have : Continuous fun q : Mat d × Mat d ↦ vecNorm (matVecMul q.1 ζ) := by
      unfold vecNorm matVecMul
      fun_prop
    exact ENNReal.measurable_ofReal.comp (this.measurable.pow_const p)
  let e : B × C ≃ D := (Equiv.prodCongr (osc_coarseEquiv hn) (Equiv.refl C)).trans (blockCellEquiv hn hk)
  have he (q : B × C) : latticePt n (e q : Fin d → ℤ) = latticePt k q.1.1 + latticePt n q.2.1 := by
    have h : ((e q : D) : Fin d → ℤ) = (osc_coarseEquiv hn q.1).1 + q.2.1 :=
      blockCellEquiv_apply_val hn hk (osc_coarseEquiv hn q.1, q.2)
    rw [h, latticePt_add, osc_coarseEquiv_apply_val, osc_latticePt_scale hn]
  have hsub0 : cube (0 : Vec d) (-2) ⊆ cube 0 0 := TwoLevel.chainA_cube_subset _ (by norm_num)
  have hu (b : B) :
      ∫⁻ ω, ENNReal.ofReal (lowCellMoment M.nu_pos 0 (-latticePt k b.1) n p (cube 0 k) ω ζ)
        ∂M.P.toMeasure = (Fintype.card C : ℝ≥0∞)⁻¹ * ∑ c : C, f (e (b, c)) := by
    rw [lintegral_lowCellMoment M _ (hy b.1 (ivcells_mem_cellIndex.1 b.2)) hn p ζ]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun c _ ↦ ?_)
    have hs : cube (latticePt n (e (b, c) : Fin d → ℤ)) n ⊆ cube (0 : Vec d) 0 :=
      (quenched_cells_subset (hn.trans hk) (e (b, c)).2).trans hsub0
    have h := gndesc_lintegral_translate d hd cstar γ hcstar M hM hR (-latticePt k b.1) 0 0 _ hs hs hG
    have hq : -latticePt k b.1 + latticePt n (e (b, c) : Fin d → ℤ) = latticePt n c.1 := by
      rw [he, neg_add_cancel_left]
    rw [hq, add_zero] at h
    exact h
  have hX : ∫⁻ ω, ENNReal.ofReal (lowCellMoment M.nu_pos 0 0 n p (cube 0 (-2)) ω ζ) ∂M.P.toMeasure =
      (Fintype.card B : ℝ≥0∞)⁻¹ * ∑ b : B, (Fintype.card C : ℝ≥0∞)⁻¹ * ∑ c : C, f (e (b, c)) := by
    rw [lintegral_lowCellMoment M 0 hsub0 (hn.trans hk) p ζ, ← Finset.mul_sum, ← mul_assoc]
    change (Fintype.card D : ℝ≥0∞)⁻¹ * ∑ z : D, f z = _
    rw [← e.sum_comp, Fintype.sum_prod_type, ← Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul,
      ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _))]
  have hB : Nonempty B := ⟨⟨0, recurrence_zero_mem_cellIndex d k (-2)⟩⟩
  by_contra! hlt
  set X := ∫⁻ ω, ENNReal.ofReal (lowCellMoment M.nu_pos 0 0 n p (cube 0 (-2)) ω ζ) ∂M.P.toMeasure
  have h1 : ∑ _b : B, X < ∑ b : B, (Fintype.card C : ℝ≥0∞)⁻¹ * ∑ c : C, f (e (b, c)) :=
    ENNReal.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ ↦
      hu b ▸ hlt b.1 (ivcells_mem_cellIndex.1 b.2)
  have hc0 : (Fintype.card B : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hX, ← mul_assoc,
    ENNReal.mul_inv_cancel hc0 (ENNReal.natCast_ne_top _), one_mul] at h1
  exact lt_irrefl _ h1

end QuenchedIntermittency.OrderLowerFinal
