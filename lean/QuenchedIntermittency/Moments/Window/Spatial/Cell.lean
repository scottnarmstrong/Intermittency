module

public import QuenchedIntermittency.Moments.Window.Spatial.Cells
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Exports.ABKInputsP3
public import IntermittentField.Frozen.Defs.cubeMatrix
public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Frozen.Defs.sigmaBar
import IntermittentField.Exponents.Maximal.Homogeneity
import IntermittentField.Exponents.Maximal.Geometry
import IntermittentField.Exponents.Joining.Window.Det
import IntermittentField.Exponents.Second.Det
import AnomalousScaling.Weighted.Defs.Homogeneity
import AnomalousScaling.Weighted.Defs.Continuity
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.Compare.OffGrid

/-!
# Proposition 5.4(b), Step 1: the cell average of one window

`sections/03-moments.tex:96-98`. For a window `w` of rotation `1`, scale `l ≥ n + 2` in `□_m` and the solution `u` of
the equation of `a_m(ω)` in `□_m`, the average of `|𝔹_{□_m,Q} ξ|^p` over the cells `Q` of the inner cube is at most
`d^p M(W_w; u)^p ∑_j S^♭_{w,e_j}` (the homogeneity bound of AZ Definition 8.1 for the pair `(u, 0)`,
`|y|^p ≤ d^p ∑ |y_j|^p`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.Weighted
  AnomalousScaling.Root IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open scoped ENNReal

namespace QuenchedIntermittency.Moments

variable {d : ℕ} [NeZero d]

/-- **The cell average of one window**, in `ℝ≥0∞`: `A_w ≤ d^p M(W_w;u)^p ∑_j S^♭_{w,e_j}`. -/
theorem qiwinB2_cell_le (M : ABKModel d) (Cδ : ℝ) {n m : ℤ} {p : ℝ} (hp : 1 ≤ p) (w : Window d)
    (hw : w.rot = 1) (hn : n + 2 ≤ w.scale) (hm : w.scale ≤ m) (hsub : w.carrier ⊆ cube 0 m)
    (ω : ℤ → ShellField d) (ξ : Vec d) (u : H1Function (cube 0 m))
    (hu : IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube 0 m) u 0)
    (hgr : u.grad =ᵐ[volume.restrict (cube 0 m)] solutionGrad (cube 0 m) (cube_isDomain 0 m)
      (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0) :
    ENNReal.ofReal (cellAvg {z : Fin d → ℤ | latticePt n z ∈ cube w.centre (w.scale - 2)} fun z ↦
        vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ^ p) ≤
      ENNReal.ofReal ((d : ℝ) ^ p) * ENNReal.ofReal (cubeOscillation (cube w.centre w.scale) w.scale u.toFun) ^ p *
        ∑ j : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single j 1) p m w ω := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨z₀, hz₀⟩ := qiwinB2_centre_lattice w hn
  have hcar : w.carrier = cube w.centre w.scale := exmax_carrier_of_rot_one hw
  have hrot : (w.rot : Mat d) = 1 := by rw [hw]; rfl
  have hdom := isDomain_window w
  have hfin : (cellIndex d n (w.scale - 2)).Finite := finite_cellIndex_window (by omega)
  have hcell : ∀ z ∈ cellIndex d n (w.scale - 2),
      cube (w.centre + (3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n ⊆ cube 0 m := fun z hz ↦
    ((cube_cellPartition (by omega : n ≤ w.scale - 2) w.centre).2.1 z hz).trans
      ((exjwin_cube_mono w.centre (by omega : w.scale - 2 ≤ w.scale)).trans (hcar ▸ hsub))
  -- the solution on the window
  have hres := isDivFormWeakSolutionOn_restrict hdom.1 hsub hu
  have hM1 := fun j : Fin d ↦ exmax_M1 M Cδ (l' := m) (top := m) (w := w) hn hm le_rfl
    (e' := Pi.single j 1) (by simp [Pi.single_eq_zero_iff]) hp0 ω (u.restrict hdom.1 hsub) hres
  set G := solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 with hG
  have hwcm : ∀ j : Fin d, ENNReal.ofReal (windowCellMoment n (Pi.single j 1) p w G) ≤
      ENNReal.ofReal (cubeOscillation w.carrier w.scale u.toFun) ^ p *
        flatObservable (sigmaBar M) Cδ M.nu n (Pi.single j 1) p m w ω := fun j ↦ by
    rw [← windowCellMoment_congr_ae hn (Pi.single j 1) p
      (ae_restrict_of_ae_restrict_of_subset hsub hgr)]
    exact hM1 j
  -- the pointwise bound for the cells
  have hg : ∀ z ∈ cellIndex d n (w.scale - 2),
      vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (w.centre + (3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n) ω) ξ) ^ p ≤
        (d : ℝ) ^ p * ∑ j : Fin d, |vecDot (Pi.single j 1)
          (volumeAverageVec (cube (w.centre + (3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n) G)| ^ p := fun z hz ↦ by
    rw [extwo_cubeMatrix_eq_volumeAverage M m 0 ω ξ (hcell z hz) (g := G) Filter.EventuallyEq.rfl]
    refine (qiwinB2_vecNorm_rpow_le _ hp).trans (le_of_eq (congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)))
    simp [vecDot, Pi.single_apply]
  rw [← hcar]
  rw [qiwinB2_cellAvg_eq w hz₀ fun z ↦ vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ^ p]
  simp only [qiwinB2_latticePt_add w hz₀]
  have hmv : matVecMul (1 : Mat d) = id := funext Matrix.one_mulVec
  have hwc : ∀ j : Fin d, windowCellMoment n (Pi.single j 1) p w G =
      (∑ z ∈ hfin.toFinset, |vecDot (Pi.single j 1)
        (volumeAverageVec (cube (w.centre + (3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n) G)| ^ p) /
        (cellIndex d n (w.scale - 2)).ncard := fun j ↦ by
    unfold windowCellMoment
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    simp only [hrot, hmv, id, compare_rotCube_one]
  have hreal : (∑ᶠ z ∈ cellIndex d n (w.scale - 2), vecNorm (matVecMul
      (cubeMatrix M.nu_pos m 0 (cube (w.centre + (3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n) ω) ξ) ^ p) /
      (cellIndex d n (w.scale - 2)).ncard ≤ (d : ℝ) ^ p * ∑ j, windowCellMoment n (Pi.single j 1) p w G := by
    simp only [hwc]
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← Finset.sum_div, Finset.sum_comm, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun z hz ↦ hg z (hfin.mem_toFinset.1 hz)
  refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg
    fun j _ ↦ windowCellMoment_nonneg _ _ _ _ _, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ hwcm j

end QuenchedIntermittency.Moments
