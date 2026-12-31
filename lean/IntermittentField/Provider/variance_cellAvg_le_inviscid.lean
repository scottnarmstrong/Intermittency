module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.height
public import Mathlib.Probability.Moments.Variance
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
import AnomalousScaling.Frozen.neZero_of_model
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Frozen.tendsto_cubeMatrix_inviscidCellMatrix
import IntermittentField.Frozen.variance_cellAvg_le
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Zero.Comparison.Height
import IntermittentField.Variance.Main.Cells
import IntermittentField.Zero.LLN.Var.Cell
import IntermittentField.Zero.LLN.Var.Limit

/-! # Proof of `variance_cellAvg_le_inviscid` (Corollary 3.12(b) at `ν = 0`)

By `variance_cellAvg_le` at small `ν' > 0` (`ϱ_{n+2}(ν') ≤ 1`, and `H^{ν'}_m(n) ≤ H⁰_m(n)` by
`zcomp_height_close`), the variance of the average of `ψ(𝔹_Q^{(m,ν')})` is at most
`C (Sψ² + Lψ²) γ`. As `ν' ↓ 0` the bounded average converges almost surely to the inviscid one
(`tendsto_cubeMatrix_inviscidCellMatrix`, finitely many cells, `ψ` continuous), so bounded
convergence (`zllnV_variance_le_of_tendsto`) passes the bound to the limit.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

theorem variance_cellAvg_le_inviscid (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ T : ℝ, ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + 2 ≤ m → height 0 γ cstar m n ≤ T →
    ∀ w : (Fin d → ℤ) → ℝ, (∀ y, |w y| ≤ 1) →
    ∀ (ψ : Mat d → ℝ) (Sψ Lψ : ℝ), (∀ A, |ψ A| ≤ Sψ) →
      (∀ A B, |ψ A - ψ B| ≤ Lψ * Book.Ch02.matrixOperatorNorm (A - B)) →
      variance (fun ω ↦ cellAvg (cellIndex d n (m - 2)) fun y ↦
          w y * ψ (inviscidCellMatrix m (latticePt n y) n ω)) M.P.toMeasure ≤
        C * (Sψ ^ 2 + Lψ ^ 2) * γ := by
  intro T
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, γ₁, hγ₁, H1⟩ := IntermittentField.variance_cellAvg_le d hd cstar hcstar 1 T
  obtain ⟨γA, hγA, H2⟩ := IntermittentField.tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hcstar
  refine ⟨C, min γ₁ (min γA (1 / 4)), lt_min hγ₁ (lt_min hγA (by norm_num)), ?_⟩
  intro γ hγ hle M hM hrot n m hnm hT w hw ψ Sψ Lψ hS hL
  have hγ1 : γ ≤ γ₁ := hle.trans (min_le_left _ _)
  have hγA' : γ ≤ γA := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ4 : γ ≤ 1 / 4 := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hSψ : 0 ≤ Sψ := (abs_nonneg _).trans (hS 0)
  -- the index set of cells and the continuity of `ψ`
  have hfin : (cellIndex d n (m - 2)).Finite := finite_cellIndex d n (m - 2)
  have hψc : Continuous ψ := by
    refine continuous_iff_continuousAt.2 fun A ↦ ?_
    have hn : Tendsto (fun B : Mat d ↦ Book.Ch02.matrixOperatorNorm (B - A)) (𝓝 A) (𝓝 0) := by
      have hc : Continuous fun B : Mat d ↦ Book.Ch02.matrixOperatorNorm (B - A) :=
        ShellField.continuous_matrixOperatorNorm.comp (continuous_id.sub continuous_const)
      simpa using hc.tendsto A
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun B ↦ ?_)
      (by simpa using hn.const_mul Lψ))
    rw [Real.dist_eq]
    exact hL B A
  -- the families of averages
  let X : {v : ℝ // 0 < v} → (ℤ → ShellField d) → ℝ := fun ν ω ↦
    cellAvg (cellIndex d n (m - 2)) fun y ↦
      w y * ψ (cubeMatrix ν.2 m 0 (cube (latticePt n y) n) ω)
  have hb : ∀ ν ω, |X ν ω| ≤ Sψ := fun ν ω ↦
    crvar2_abs_cellAvg_le hfin hSψ fun y ↦ by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hw _)).trans (hS _)
  have hm : ∀ ν, AEMeasurable (X ν) M.P.toMeasure := fun ν ↦ by
    have := hfin.fintype
    simp only [X, cellAvg, finsum_eq_sum_of_fintype]
    refine AEMeasurable.div_const (Finset.aemeasurable_fun_sum _ fun y _ ↦ ?_) _
    refine (hψc.measurable.comp_aemeasurable ?_).const_mul _
    exact gndesc_aemeasurable_cubeMatrix { M with nu := ν.1, nu_pos := ν.2 } m 0
      (AnomalousScaling.measurableSet_cube _ _) (zllnV_cube_subset hnm y.2)
  have hlim : ∀ᵐ ω ∂M.P.toMeasure, Tendsto (fun ν ↦ X ν ω)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 (cellAvg (cellIndex d n (m - 2)) fun y ↦
        w y * ψ (inviscidCellMatrix m (latticePt n y) n ω))) := by
    have := hfin.fintype
    have hall : ∀ᵐ ω ∂M.P.toMeasure, ∀ y : cellIndex d n (m - 2),
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦ cubeMatrix ν.2 m 0 (cube (latticePt n y) n) ω)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 (inviscidCellMatrix m (latticePt n y) n ω)) :=
      ae_all_iff.2 fun y ↦
        (H2 γ hγ hγA' M hM hrot m n y (zllnV_cube_subset hnm y.2)).1
    filter_upwards [hall] with ω h
    simp only [X, cellAvg, finsum_eq_sum_of_fintype]
    exact (tendsto_finsetSum _ fun y _ ↦
      ((hψc.tendsto _).comp (h y)).const_mul (w y)).div_const _
  -- the variance bound at small viscosity
  have hv : ∀ᶠ ν in comap Subtype.val (𝓝[>] (0 : ℝ)), variance (X ν) M.P.toMeasure ≤
      C * (Sψ ^ 2 + Lψ ^ 2) * γ := by
    have hρ : Tendsto (fun ν : ℝ ↦ molecularRatio ν γ cstar (n + 2)) (𝓝 0) (𝓝 0) := by
      have : Continuous fun ν : ℝ ↦ molecularRatio ν γ cstar (n + 2) := by
        unfold molecularRatio; fun_prop
      simpa [molecularRatio] using this.tendsto 0
    have hρ1 : ∀ᶠ ν in 𝓝[>] (0 : ℝ), molecularRatio ν γ cstar (n + 2) ≤ 1 :=
      (hρ.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))).filter_mono nhdsWithin_le_nhds
    filter_upwards [(tendsto_comap (f := (Subtype.val : {v : ℝ // 0 < v} → ℝ))).eventually hρ1]
      with ν hν
    have hh : height ν.1 γ cstar m n ≤ T :=
      (sub_nonneg.1 (zcomp_height_close hcstar ⟨hγ, hγ4⟩ ν.2.le le_rfl (by omega)).1).trans hT
    exact H1 γ hγ hγ1 { M with nu := ν.1, nu_pos := ν.2 } hM hrot n m hnm hν hh w hw ψ Sψ Lψ hS hL
  have : NeBot (comap (Subtype.val : {v : ℝ // 0 < v} → ℝ) (𝓝[>] 0)) :=
    comap_neBot fun t ht ↦ by
      obtain ⟨x, hxt, hx⟩ := Filter.nonempty_of_mem (inter_mem ht self_mem_nhdsWithin :
        t ∩ Set.Ioi 0 ∈ 𝓝[>] (0 : ℝ))
      exact ⟨⟨x, hx⟩, hxt⟩
  exact zllnV_variance_le_of_tendsto _ hm hb hlim hv

end

end IntermittentField.Provider
