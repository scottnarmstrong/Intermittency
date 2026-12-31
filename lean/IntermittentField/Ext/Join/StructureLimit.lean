module

public import IntermittentField.Ext.Scale.Limit
public import IntermittentField.Inviscid.Scaling.Viscosity
import IntermittentField.Inviscid.Scaling.Cells
import IntermittentField.Inviscid.Cells.Structure
import IntermittentField.Inviscid.Limit.Scale
import IntermittentField.Inviscid.Bridge.Cutoff
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import AnomalousScaling.TwoLevel.Window.Objects

/-! The positive-viscosity dilation carries the order-`p` inviscid limit from outer
scale zero to all outer scales (§11.1, (11.3)). -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 SpontaneousStochasticity
open scoped ENNReal Pointwise

namespace IntermittentField

/-- The structure function at a positive viscosity depends on the two scales only through their difference, after the
rescaling of the viscosity. -/
theorem exjoin_structure_rescale {d : ℕ} [NeZero d] (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (hcstar : 0 < cstar) (hγ : 0 < γ)
    (e' : Vec d) (p : ℝ) (m n : ℤ) (hl : n + 2 ≤ m)
    (ν : {v : ℝ // 0 < v}) :
    let ν' := ivscale_viscosity γ m ν
    structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p m n hl =
      structureFn { M with nu := ν'.1, nu_pos := ν'.2 } e' p 0 (n - m) (by omega) := by
  intro ν'
  have hg := hM.1
  have hP := ivbridge_shellLaw M hM hcstar
  have hreg := (ivbridge_regEvent_properties M hM hcstar).2.1
  have hae : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ ivbridge_regEvent M :=
    by rw [ae_iff]; exact (prob_compl_eq_zero_iff (ivbridge_regEvent_properties M hM hcstar).1).2 hreg
  have hset : cellIndex d n (m - 2) = cellIndex d (n - m) (-2) := by
    rw [show m - 2 = -2 + m by ring, ivcells_cellIndex_shift]
  unfold structureFn
  let G : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal
    (cellAvg (cellIndex d (n - m) (-2)) fun y ↦
      vecNorm (matVecMul (matTranspose
        (cellMatrix ν'.2 (show n - m + 2 ≤ 0 by omega) (z := 0) (z' := y) (by simp) ω)) e') ^ p)
  calc
    _ = ∫⁻ ω, G (Shell.dilate γ m ω) ∂M.P.toMeasure := by
      refine lintegral_congr_ae (hae.mono fun ω hω ↦ ?_)
      refine congrArg ENNReal.ofReal (ivcells_cellAvg_congr hset fun y ↦ ?_)
      have hy : y.1 ∈ cellIndex d (n - m) (-2) := hset ▸ y.2
      have hQ := ivcells_cell_subset (by omega : n - m ≤ -2) hy
      have hs := ivscale_cubeMatrix M (hg.symm ▸ hγ) hω 0 m ν hQ
      have hlattice : (3 : ℝ) ^ m • latticePt (n - m) y.1 = latticePt n y.1 := by
        unfold latticePt
        rw [smul_smul, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), show m + (n - m) = n by ring]
      rw [ivcells_smul_cube, hlattice, show n - m + m = n by ring, zero_add, hg] at hs
      rw [← cubeMatrix_eq_cellMatrix ν.2 hl (z := 0) (z' := y.1) (by simp),
        ← cubeMatrix_eq_cellMatrix ν'.2 (show n - m + 2 ≤ 0 by omega)
          (z := 0) (z' := y.1) (by simpa only [sub_zero, zero_sub] using hy)]
      simpa only [TwoLevel.latticePt_zero, ν'] using
        congrArg (fun B ↦ vecNorm (matVecMul (matTranspose B) e') ^ p) hs
    _ = _ := (Shell.measurePreserving_dilate hP m).lintegral_comp_emb
      (ivcells_measurableEmbedding_dilate γ m) G

/-- At fixed scales `m,n`, the viscous structure function converges to the inviscid
structure function of depth `m-n` for every positive order. -/
theorem exjoin_structure_limit (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ p : ℝ, 0 < p → ∀ (m n : ℤ) (hl : n + 2 ≤ m),
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦ structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p m n hl)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 (inviscidStructureFn M e' p (m - n) (by omega))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₀, hγ₀, H⟩ := scale_limit d hd cstar hcstar
  refine ⟨γ₀, hγ₀, fun γ hγ hle M hM hrot e' he p hp m n hl ↦ ?_⟩
  have ht := (H γ hγ hle M hM hrot e' he p hp (m - n) (by omega)).comp (ivlim_tendsto_viscosity γ m)
  refine ht.congr fun ν ↦ ?_
  let ν' := ivscale_viscosity γ m ν
  have heq (r s : ℤ) (hrs : r = s) (hr : r + 2 ≤ 0) (hs : s + 2 ≤ 0) :
      structureFn { M with nu := ν'.1, nu_pos := ν'.2 } e' p 0 r hr =
        structureFn { M with nu := ν'.1, nu_pos := ν'.2 } e' p 0 s hs := by
    subst s
    rfl
  exact (heq _ _ (by ring) _ (by omega)).trans
    (exjoin_structure_rescale M hM hcstar.1 hγ e' p m n hl ν).symm

end IntermittentField
