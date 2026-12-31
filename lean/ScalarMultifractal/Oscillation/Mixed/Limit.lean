module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cubeAverage
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import ScalarMultifractal.Oscillation.Window.Cell
import AnomalousScaling.Model.CellPartition.Basic
import IntermittentField.Frozen.eq_cubeMatrix_iff
import IntermittentField.Frozen.tendsto_cubeMatrix_inviscidCellMatrix
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Inviscid.Limit.Dict
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import ScalarMultifractal.Cells.Family

/-!
# The largest cell gradient as the viscosity tends to zero

`sections/06-pressure.tex:119` ("We let `ν ↓ 0` at fixed `m, j`"): almost surely the largest cell gradient `L_j(I)`
formed with `𝔹_Q^{(0,ν)}` converges to the one formed with `𝔹_Q^{(0,0)}`, by *The intermittent field*, Theorem 3.1(b),
and Fatou's lemma gives the moments.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField Filter Topology
  ScalarMultifractal.Oscillation.Window
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Oscillation.Mixed

/-- **Fatou's lemma for `L_j(I)`**: a bound `B ν` of the moments at small `ν > 0` which converges to `L` gives the bound `L`
at `ν = 0`. -/
theorem exists_lintegral_cellMax_le_of_tendsto (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (y : Fin d → ℤ) {k n : ℤ}, n ≤ k → cube (latticePt k y) k ⊆ cube 0 0 → ∀ (ξ : Vec d) {p : ℝ}, 0 ≤ p →
    ∀ {B : {v : ℝ // 0 < v} → ℝ≥0∞} {L : ℝ≥0∞}, Tendsto B (comap Subtype.val (𝓝[>] 0)) (𝓝 L) →
    (∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
      ∫⁻ ω, cellMax y k n (fun c ↦ cubeAverage ν.2 0 0 ω (cube c n) ξ) ^ p ∂M.P.toMeasure ≤ B ν) →
    ∫⁻ ω, cellMax y k n (fun c ↦ matVecMul (inviscidCellMatrix 0 c n ω) ξ) ^ p ∂M.P.toMeasure ≤ L := by
  obtain ⟨γ₀, hγ₀, H⟩ := tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hcstar
  refine ⟨γ₀, hγ₀, fun γ hγ hle M hM hrot y {k n} hn hy ξ {p} hp {B L} hB hle' ↦ ?_⟩
  have hfin : (cellIndex d n k).Finite := finite_cellIndex d n k
  have hsub : ∀ z ∈ cellIndex d n k, cube (latticePt k y + latticePt n z) n ⊆ cube 0 0 := fun z hz ↦
    ((cube_cellPartition hn _).2.1 z hz).trans hy
  have hcont : Continuous fun A : Mat d ↦ ENNReal.ofReal (vecNorm (matVecMul A ξ)) := by
    refine ENNReal.continuous_ofReal.comp ?_
    unfold vecNorm matVecMul
    fun_prop
  have hmat : ∀ (ν : {v : ℝ // 0 < v}), ∀ z ∈ cellIndex d n k, ∀ ω : ℤ → ShellField d,
      cubeAverage ν.2 0 0 ω (cube (latticePt k y + latticePt n z) n) ξ =
        matVecMul (cubeMatrix ν.2 0 0 (cube (latticePt k y + latticePt n z) n) ω) ξ := fun ν z hz ω ↦
    ((eq_cubeMatrix_iff ν.2 0 0 _ (cube_isDomain _ _) (hsub z hz) ω _).1 rfl ξ).symm
  have hmeas : ∀ ν : {v : ℝ // 0 < v}, AEMeasurable (fun ω ↦
      cellMax y k n (fun c ↦ cubeAverage ν.2 0 0 ω (cube c n) ξ) ^ p) M.P.toMeasure := fun ν ↦ by
    refine AEMeasurable.pow_const (AEMeasurable.biSup _ hfin.countable fun z hz ↦ ?_) p
    simp only [hmat ν z hz]
    exact hcont.measurable.comp_aemeasurable (gndesc_aemeasurable_cubeMatrix
      { M with nu := ν.1, nu_pos := ν.2 } 0 0 (cube_isDomain _ _).1.measurableSet (hsub z hz))
  have hlim : ∀ᵐ ω ∂M.P.toMeasure, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
      cellMax y k n (fun c ↦ cubeAverage ν.2 0 0 ω (cube c n) ξ) ^ p) (comap Subtype.val (𝓝[>] 0))
      (𝓝 (cellMax y k n (fun c ↦ matVecMul (inviscidCellMatrix 0 c n ω) ξ) ^ p)) := by
    have hae : ∀ᵐ ω ∂M.P.toMeasure, ∀ z ∈ cellIndex d n k, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        cubeMatrix ν.2 0 0 (cube (latticePt k y + latticePt n z) n) ω) (comap Subtype.val (𝓝[>] 0))
        (𝓝 (inviscidCellMatrix 0 (latticePt k y + latticePt n z) n ω)) := by
      refine (ae_ball_iff hfin.countable).2 fun z hz ↦ ?_
      have h := hsub z hz
      rw [Cells.latticePt_add_latticePt hn] at h ⊢
      exact (H γ hγ hle M hM hrot 0 n _ h).1
    filter_upwards [hae] with ω hω
    refine (ENNReal.continuous_rpow_const.tendsto _).comp ?_
    have hsup : ∀ F : Vec d → Vec d, cellMax y k n F =
        hfin.toFinset.sup fun z ↦ ENNReal.ofReal (vecNorm (F (latticePt k y + latticePt n z))) := fun F ↦ by
      simp only [cellMax, Finset.sup_eq_iSup, Set.Finite.mem_toFinset]
    simp only [hsup]
    refine Tendsto.finset_sup_nhds_apply fun z hz ↦ ?_
    have hz' := hfin.mem_toFinset.1 hz
    simp only [hmat _ z hz' ω]
    exact (hcont.tendsto _).comp (hω z hz')
  calc ∫⁻ ω, cellMax y k n (fun c ↦ matVecMul (inviscidCellMatrix 0 c n ω) ξ) ^ p ∂M.P.toMeasure
      = ∫⁻ ω, liminf (fun ν : {v : ℝ // 0 < v} ↦ cellMax y k n (fun c ↦ cubeAverage ν.2 0 0 ω (cube c n) ξ) ^ p)
          (comap Subtype.val (𝓝[>] 0)) ∂M.P.toMeasure := lintegral_congr_ae (hlim.mono fun ω h ↦ by
        have := ivlim_neBot
        exact h.liminf_eq.symm)
    _ ≤ liminf (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, cellMax y k n (fun c ↦ cubeAverage ν.2 0 0 ω (cube c n) ξ) ^ p
          ∂M.P.toMeasure) (comap Subtype.val (𝓝[>] 0)) := lintegral_liminf_le' hmeas
    _ ≤ liminf B (comap Subtype.val (𝓝[>] 0)) := liminf_le_liminf hle'
    _ = L := by
        have := ivlim_neBot
        exact hB.liminf_eq

end ScalarMultifractal.Oscillation.Mixed
