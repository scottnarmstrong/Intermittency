module

public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
import IntermittentField.Ext.IncRate.Vectors
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Exponents.Oscillation.Limit
import IntermittentField.Exponents.Conventions.Moment
import IntermittentField.Frozen.inviscidStructureFn_eq
import IntermittentField.Frozen.tendsto_cubeMatrix_inviscidCellMatrix
import IntermittentField.Zero.Cells.Seq
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.Algebra

/-!
# Viscous limit of fixed-direction cell moments

The positive-viscosity projected moment tends to its inviscid counterpart by
the cell-matrix convergence in (L^p), over the finitely many cells of (A_*).
Source: *The intermittent field*, 08-exponents.tex:422.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Filter Topology
open scoped ENNReal

namespace IntermittentField

/-- Fixed-direction moments on the cells of (A_*) have a finite, a.e. measurable
inviscid value and converge to it as the viscosity tends to zero. -/
theorem incrate_tendsto_projection (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ e v : Vec d, vecNorm e = 1 → vecNorm v = 1 → ∀ p : ℝ, 2 ≤ p →
    ∀ (N : ℤ), 2 ≤ N →
      let X₀ := fun ω ↦ ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦
        |vecDot v (matVecMul (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) e)| ^ p)
      AEMeasurable X₀ M.P.toMeasure ∧ (∫⁻ ω, X₀ ω ∂M.P.toMeasure) < ⊤ ∧
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ENNReal.ofReal
          (cellAvg (cellIndex d (-N) (-2)) fun y ↦
            |vecDot v (matVecMul (cubeMatrix ν.2 0 0 (cube (latticePt (-N) y) (-N)) ω) e)| ^ p)
              ∂M.P.toMeasure)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 (∫⁻ ω, X₀ ω ∂M.P.toMeasure)) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨γ₀, hγ₀, H₀⟩ := zcells_aemeasurable_inviscidCellMatrix d hd cstar hcstar
  obtain ⟨γ₁, hγ₁, H₁⟩ := tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, H₂⟩ := incrate_vectors d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, H₃⟩ := inviscidStructureFn_eq d hd cstar hcstar
  refine ⟨min (min γ₀ γ₁) (min γ₂ γ₃), lt_min (lt_min hγ₀ hγ₁) (lt_min hγ₂ hγ₃), ?_⟩
  intro γ hγ hγA M hM hR e v he hv p hp N hN X₀
  let S := cellIndex d (-N) (-2)
  let F : Filter {v : ℝ // 0 < v} := comap Subtype.val (𝓝[>] 0)
  let B₀ (y : S) := inviscidCellMatrix 0 (latticePt (-N) y.val) (-N)
  let B (ν : {v : ℝ // 0 < v}) (y : S) := cubeMatrix ν.2 0 0 (cube (latticePt (-N) y.val) (-N))
  let P (A : Mat d) := |vecDot v (matVecMul A e)|
  have hP : Continuous P := (exosc_continuous_vecDot_mulVec v e).abs
  have hp0 : 0 < p := by linarith
  have hSf : S.Finite := finite_cellIndex d _ _
  let : Fintype S := hSf.fintype
  let : Nonempty S := ⟨⟨0, by simp [S, cellIndex]⟩⟩
  have hsub (y : S) : cube (latticePt (-N) y) (-N) ⊆ cube (0 : Vec d) 0 :=
    (TwoLevel.latticePt_zero (-N)) ▸
      (gndesc_cell_subset (x := 0) (by omega : -N + 2 ≤ (0 : ℤ))
        (by simpa only [S, sub_zero, zero_sub] using y.2)).2
  have hB₀ (y : S) : AEMeasurable (B₀ y) M.P.toMeasure :=
    H₀ γ hγ (hγA.trans ((min_le_left _ _).trans (min_le_left _ _))) M hM hR 0 (-N) y.val (hsub y)
  have hB (ν : {v : ℝ // 0 < v}) (y : S) : AEMeasurable (B ν y) M.P.toMeasure :=
    gndesc_aemeasurable_cubeMatrix { M with nu := ν.1, nu_pos := ν.2 } 0 0
      (measurableSet_cube _ _) (by simpa using hsub y)
  let X (ν : {v : ℝ // 0 < v}) (y : S) (ω : ℤ → ShellField d) := P (B ν y ω)
  let Y (y : S) (ω : ℤ → ShellField d) := P (B₀ y ω)
  have hXm (ν : {v : ℝ // 0 < v}) (y : S) : AEMeasurable (X ν y) M.P.toMeasure :=
    hP.measurable.comp_aemeasurable (hB ν y)
  have hYm (y : S) : AEMeasurable (Y y) M.P.toMeasure :=
    hP.measurable.comp_aemeasurable (hB₀ y)
  have hAEM : AEMeasurable X₀ M.P.toMeasure :=
    (gndesc_aemeasurable_cellAvg hSf (fun y ↦ (hYm y).pow_const p)).ennreal_ofReal
  have hfin : (∫⁻ ω, X₀ ω ∂M.P.toMeasure) < ⊤ := by
    have h := (H₂ γ hγ (hγA.trans ((min_le_right _ _).trans (min_le_left _ _)))
      M hM hR v e v hv he hv p hp N hN).2.2
    have hN' : (0 : ℤ) - -N = N := by ring
    have hS₀ := (H₃ γ hγ (hγA.trans ((min_le_right _ _).trans (min_le_right _ _))) M hM hR
      v hv p hp 0 (-N) (by omega)).2
    simp only [hN'] at hS₀
    refine lt_of_le_of_lt ?_ (h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS₀))
    refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (gndesc_cellAvg_mono hSf fun y ↦ ?_)
    exact Real.rpow_le_rpow (abs_nonneg _) (by
      simpa only [hv, one_mul] using abs_vecDot_le_vecNorm_mul_vecNorm v (matVecMul (B₀ y ω) e)) hp0.le
  refine ⟨hAEM, hfin, ?_⟩
  have hYsum := gndesc_lintegral_cellAvg (μ := M.P.toMeasure) hSf
    (fun y ω ↦ Y y ω ^ p) (fun y ↦ (hYm y).pow_const p)
    (fun y ω ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hXsum (ν : {v : ℝ // 0 < v}) := gndesc_lintegral_cellAvg (μ := M.P.toMeasure) hSf
    (fun y ω ↦ X ν y ω ^ p) (fun y ↦ (hXm ν y).pow_const p)
    (fun y ω ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hcard : (Nat.card S : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hsum : (∑ y : S, ∫⁻ ω, ENNReal.ofReal (Y y ω ^ p) ∂M.P.toMeasure) < ⊤ := by
    change (∫⁻ ω, X₀ ω ∂M.P.toMeasure) = _ at hYsum
    rw [hYsum, finsum_eq_sum_of_fintype] at hfin
    by_contra! h
    rw [top_le_iff.mp h, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (by simp))] at hfin
    exact (lt_irrefl _ hfin)
  have hmoment (y : S) : Tendsto (fun ν ↦ ∫⁻ ω, ENNReal.ofReal (X ν y ω ^ p) ∂M.P.toMeasure)
      F (𝓝 (∫⁻ ω, ENNReal.ofReal (Y y ω ^ p) ∂M.P.toMeasure)) := by
    refine exconv_tendsto_lintegral_rpow (by linarith) (fun ν ↦ hXm ν y) (hYm y)
      (fun _ _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
      ((Finset.single_le_sum (f := fun z : S ↦ ∫⁻ ω, ENNReal.ofReal (Y z ω ^ p) ∂M.P.toMeasure)
        (fun _ _ ↦ zero_le) (Finset.mem_univ y)).trans_lt hsum) ?_
    have hLp := (H₁ γ hγ (hγA.trans ((min_le_left _ _).trans (min_le_right _ _))) M hM hR
      0 (-N) y (hsub y)).2 p hp0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLp (fun _ ↦ zero_le)
      (fun ν ↦ lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_)
    apply Real.rpow_le_rpow (abs_nonneg _) _ hp0.le
    refine (abs_abs_sub_abs_le _ _).trans ?_
    have hlinear : vecDot v (matVecMul (B ν y ω) e) - vecDot v (matVecMul (B₀ y ω) e) =
        vecDot v (matVecMul (B ν y ω - B₀ y ω) e) := by
      rw [sub_matVecMul]
      exact (dotProduct_sub _ _ _).symm
    rw [hlinear]
    refine (abs_vecDot_le_vecNorm_mul_vecNorm _ _).trans ?_
    simpa only [hv, he, one_mul, mul_one] using
      vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (B ν y ω - B₀ y ω) e
  change Tendsto (fun ν ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg S (fun y ↦ X ν y ω ^ p)) ∂M.P.toMeasure)
    F (𝓝 (∫⁻ ω, ENNReal.ofReal (cellAvg S (fun y ↦ Y y ω ^ p)) ∂M.P.toMeasure))
  simp_rw [hXsum, hYsum, finsum_eq_sum_of_fintype]
  exact ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun y _ ↦ hmoment y) (Or.inr (by simpa using hcard))

end IntermittentField
