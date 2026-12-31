module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import IntermittentField.Frozen.Defs.chainOscillation
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Affine.Bind.Moments
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Block.Decoupling.Reindex
import IntermittentField.Frozen.height_eq_log_profile_div
import IntermittentField.Genealogy.Split.Main.Scales
import IntermittentField.Heights.Profile
import IntermittentField.Variance.Main.Cells
import LagrangianIntermittency.Affine.Harmonic.Remainder
import LagrangianIntermittency.Cubes.Oscillation.Measurable
import LagrangianIntermittency.Sobolev.Square.Equation

/-! # The coarse cell around a cell (`11-law.tex:23`)

`M_{j+2}(Q) ≤ 3^{1+d/2} M_{j+3}(Q')` for the cell `Q'` of scale `j` containing `Q ∈ 𝒞_n(□_{m-2})`,
averaged over the cells (`Q'` is uniform if `Q` is), and `H_m(j) ≤ H_m(n)`. -/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency.Affine

variable {d : ℕ}

/-- The height `H_m(l)` decreases in `l`. -/
theorem affBind_height_anti (ν : ℝ) {γ cstar : ℝ} (hγ : 0 < γ) (hc : 0 < cstar) {m n k : ℤ}
    (hnk : n ≤ k) (hkm : k ≤ m - 2) : height ν γ cstar m k ≤ height ν γ cstar m n := by
  have h0 := gnsplit_height_nonneg (ν := ν) hγ hc (m := k + 2) (l := n) (by omega)
  rw [height_eq_log_profile_div ν hγ hc (by omega : n ≤ k + 2 - 2)] at h0
  rw [height_eq_log_profile_div ν hγ hc hkm,
    height_eq_log_profile_div ν hγ hc (by omega : n ≤ m - 2)]
  have hp (x : ℝ) := (profile_pos (ν := ν) hγ hc x).ne'
  push_cast at h0 ⊢
  rw [Real.log_div (hp _) (hp _)] at h0 ⊢
  rw [Real.log_div (hp _) (hp _)]
  linarith

private theorem affBind_chain_child [NeZero d] (M : ABKModel d) (m : ℤ) (ξ : Vec d) {n j : ℤ}
    (hnj : n ≤ j) (hj : j + 3 ≤ m - 2) {I v : Fin d → ℤ} (hI : I ∈ cellIndex d j (m - 2))
    (hv : v ∈ cellIndex d n j) (ω : ℤ → ShellField d) :
    chainOscillation M m ξ n (crvar2Fine n j I v) (j + 2) ω ≤
      (3 : ℝ) ^ (((d : ℝ) + 2) / 2) * chainOscillation M m ξ j I (j + 3) ω := by
  have hpt : latticePt n (crvar2Fine n j I v) = latticePt j I + latticePt n v := by
    rw [crvar2Fine, latticePt_add, crvar2_latticePt_smul hnj]
  have hv0 : latticePt n v ∈ cube (0 : Vec d) j := by
    simpa only [zero_add, latticePt] using
      (TwoLevel.two_window_grid_centre_mem_iff (z := (0 : Vec d)) (k := n) (m := j) (j := v)).2 hv
  have hsub : cube (latticePt n (crvar2Fine n j I v)) (j + 2) ⊆ cube (latticePt j I) (j + 3) := by
    intro x hx
    rw [mem_cube_iff_norm_sub_lt] at hx hv0 ⊢
    rw [sub_zero] at hv0
    rw [hpt] at hx
    have h2 : (3 : ℝ) ^ (j + 2) = 9 * (3 : ℝ) ^ j := by
      rw [zpow_add₀ (by norm_num)]
      norm_num
      ring
    have h3 : (3 : ℝ) ^ (j + 3) = 27 * (3 : ℝ) ^ j := by
      rw [zpow_add₀ (by norm_num)]
      norm_num
      ring
    have hp : (0 : ℝ) < (3 : ℝ) ^ j := zpow_pos (by norm_num) _
    have e : x - latticePt j I = (x - (latticePt j I + latticePt n v)) + latticePt n v := by abel
    rw [e]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hU : cube (latticePt j I) (j + 3) ⊆ cube 0 m := liosc_cube_subset hj hI
  obtain ⟨W, hWu, -, -⟩ := Sobolev.ljsq_exists_h1 M m ξ ω
  have huL : MemLp (continuousSolution M m ξ ω) 2
      (volume.restrict (cube (latticePt j I) (j + 3))) := by
    have := (W.restrict (cube_isDomain (latticePt j I) (j + 3)).1 hU).memL2
    rwa [show (W.restrict (cube_isDomain (latticePt j I) (j + 3)).1 hU).toFun =
      continuousSolution M m ξ ω from hWu] at this
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have key := cubeOscillation_le_of_subset hR hR (x := latticePt n (crvar2Fine n j I v))
    (y := latticePt j I) (l' := j + 2) (l := j + 3) (u := continuousSolution M m ξ ω)
    (by simpa only [compare_rotCube_one] using hsub)
    (by simpa only [compare_rotCube_one] using huL)
  have hexp : (((j + 3 : ℤ) : ℝ) - ((j + 2 : ℤ) : ℝ)) * ((d : ℝ) + 2) / 2 =
      ((d : ℝ) + 2) / 2 := by
    push_cast
    ring
  simp only [compare_rotCube_one, hexp] at key
  rwa [affHarm_chainOscillation M m ξ n _ _ ω (hsub.trans hU),
    affHarm_chainOscillation M m ξ j I _ ω hU] at key

/-- **`‖M_{j+2}(Q)‖_r` from *The intermittent field*'s (4.14) for the cells of scale `j`**
(`11-law.tex:23`). -/
theorem affBind_chain_norm [NeZero d] (M : ABKModel d) (m : ℤ) (ξ : Vec d) {n j : ℤ}
    (hnj : n ≤ j) (hj : j + 3 ≤ m - 2) [Fintype (cellIndex d n (m - 2))] {r B : ℝ} (hr : 0 < r)
    (hB : ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d j (m - 2)) fun I ↦
      chainOscillation M m ξ j I (j + 3) ω ^ r) ∂M.P.toMeasure ≤ ENNReal.ofReal B) :
    eLpNorm (fun z : cellIndex d n (m - 2) × (ℤ → ShellField d) ↦
        chainOscillation M m ξ n z.1 (j + 2) z.2) (ENNReal.ofReal r)
        (affBind_law (cellIndex d n (m - 2)) M.P.toMeasure) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (((d : ℝ) + 2) / 2) * max B 0 ^ (1 / r)) := by
  rw [affBind_eLpNorm_avg M.P.toMeasure
    (F := fun (y : cellIndex d n (m - 2)) ω ↦ chainOscillation M m ξ n y (j + 2) ω)
    (fun y ↦ limomA_measurable_chainOscillation M m ξ (by omega) y.2)
    (fun y ω ↦ mul_nonneg (zpow_nonneg (by norm_num) _) (normalizedL2On_nonneg _ _)) hr]
  set c : ℝ := ((3 : ℝ) ^ (((d : ℝ) + 2) / 2)) ^ r with hc
  have hc0 : 0 ≤ c := by positivity
  have hle : ∫⁻ ω, ENNReal.ofReal ((∑ y : cellIndex d n (m - 2),
        chainOscillation M m ξ n y (j + 2) ω ^ r) / Fintype.card (cellIndex d n (m - 2)))
        ∂M.P.toMeasure ≤ ENNReal.ofReal (c * max B 0) := by
    have h1 (ω : ℤ → ShellField d) : (∑ y : cellIndex d n (m - 2),
          chainOscillation M m ξ n y (j + 2) ω ^ r) / Fintype.card (cellIndex d n (m - 2)) ≤
        c * cellAvg (cellIndex d j (m - 2)) fun I ↦
          chainOscillation M m ξ j I (j + 3) ω ^ r := by
      have hjm : j ≤ m - 2 := by omega
      have := (finite_cellIndex_of_le (d := d) hjm).to_subtype
      have := (finite_cellIndex_of_le (d := d) hnj).to_subtype
      have := Fintype.ofFinite (cellIndex d j (m - 2))
      have := Fintype.ofFinite (cellIndex d n j)
      have : Nonempty (cellIndex d n j) := by
        refine (Set.nonempty_of_ncard_ne_zero ?_).to_subtype
        rw [TwoLevel.ncard_cellIndex_eq_pow hnj]
        positivity
      have h0 (a : ℤ) (z : Fin d → ℤ) (i : ℤ) : 0 ≤ chainOscillation M m ξ a z i ω :=
        mul_nonneg (zpow_nonneg (by norm_num) _) (normalizedL2On_nonneg _ _)
      have hg := crvar2_cellAvg_group hnj hjm fun y : cellIndex d n (m - 2) ↦
        chainOscillation M m ξ n y (j + 2) ω ^ r
      rw [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] at hg
      rw [hg]
      simp only [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, ← mul_div_assoc,
        Finset.mul_sum]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun I _ ↦ ?_) (Nat.cast_nonneg _)
      rw [div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos), mul_comm, ← nsmul_eq_mul,
        ← Finset.card_univ, ← Finset.sum_const]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      rw [crvar2Equiv_val, hc, ← Real.mul_rpow (by positivity) (h0 _ _ _)]
      exact Real.rpow_le_rpow (h0 _ _ _) (affBind_chain_child M m ξ hnj hj I.2 v.2 ω) hr.le
    refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (h1 ω)).trans ?_
    simp_rw [ENNReal.ofReal_mul hc0]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (hB.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) _
  refine (ENNReal.rpow_le_rpow hle (by positivity)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hc0 (le_max_right _ _)) (by positivity),
    Real.mul_rpow hc0 (le_max_right _ _), hc, one_div, Real.rpow_rpow_inv (by positivity) hr.ne']

end LagrangianIntermittency.Affine
