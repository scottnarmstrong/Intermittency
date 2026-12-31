module

public import IntermittentField.Frozen.Defs.cubeMatrix
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Root.Defs.Windows
public import AnomalousScaling.Frozen.Defs.solutionFun
public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import QuenchedIntermittency.Moments.Window.Spatial.Cells
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Exponents.Maximal.Geometry
import IntermittentField.Exponents.Oscillation.Limit.Meas
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Inviscid.Bridge.Measurability

/-!
# Measurability of the spatial average and oscillation

The marginal laws in Step 4 are the original Borel shell law. The spatial
average is a.e. measurable there and the oscillation is Borel measurable.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.Moments

/-- The window's cell average is a.e. measurable under the original shell law. -/
theorem qiwinB6_measurable_cellAvg {d : ℕ} [NeZero d] (M : ABKModel d) {n m : ℤ} (w : Window d)
    (hw : w.rot = 1) (hn : n + 2 ≤ w.scale) (hU : w.carrier ⊆ cube 0 m) (ξ : Vec d) (p : ℝ) :
    AEMeasurable (fun ω ↦ ENNReal.ofReal
      (cellAvg {y : Fin d → ℤ | latticePt n y ∈ cube w.centre (w.scale - 2)} fun y ↦
        vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ) ^ p)) M.P.toMeasure := by
  obtain ⟨z₀, hz₀⟩ := qiwinB2_centre_lattice w hn
  have hf := finite_cellIndex d n (w.scale - 2)
  let f (y : Fin d → ℤ) (ω : ℤ → ShellField d) :=
    vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ) ^ p
  have hm (j : Fin d → ℤ) (hj : j ∈ hf.toFinset) : AEMeasurable (f (j + z₀)) M.P.toMeasure := by
    have hcell := (cube_cellPartition (show n ≤ w.scale - 2 by omega) w.centre).2.1 j (hf.mem_toFinset.1 hj)
    rw [← qiwinB2_latticePt_add w hz₀] at hcell
    have hQV := hcell.trans ((compare_cube_mono _ (show w.scale - 2 ≤ w.scale by omega)).trans
      (exmax_carrier_of_rot_one hw ▸ hU))
    have hc : Continuous fun B : Mat d ↦ vecNorm (matVecMul B ξ) := by
      unfold vecNorm matVecMul
      fun_prop
    exact (hc.measurable.comp_aemeasurable (gndesc_aemeasurable_cubeMatrix M m 0
      (measurableSet_cube _ _) hQV)).pow_const p
  have hsum := ((Finset.aemeasurable_fun_sum hf.toFinset hm).div_const
    ((cellIndex d n (w.scale - 2)).ncard : ℝ)).ennreal_ofReal
  change AEMeasurable (fun ω ↦ ENNReal.ofReal (cellAvg {y : Fin d → ℤ | latticePt n y ∈ cube w.centre (w.scale - 2)} (fun y ↦ f y ω))) M.P.toMeasure
  convert hsum using 1
  funext ω
  rw [qiwinB2_cellAvg_eq w hz₀ (fun y ↦ f y ω), finsum_mem_eq_finite_toFinset_sum _ hf]

/-- The oscillation on a subcube is Borel measurable at any outer cutoff. -/
theorem qiwinB6_measurable_oscillation {d : ℕ} [NeZero d] (M : ABKModel d) (m l : ℤ)
    (x ξ : Vec d) (hU : cube x l ⊆ cube 0 m) :
    Measurable fun ω ↦ ENNReal.ofReal (cubeOscillation (cube x l) l
      (TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0)) := by
  have hvol : 0 < (volume (cube x l)).toReal := by rw [TwoLevel.chain_volume_cube]; positivity
  have hc := (exosc_continuous_oscillation (measurableSet_cube x l) (cube_isDomain x l).2.1 hvol hU ξ l).comp
    (DivergenceFormProcess.Form.ZeroTraceSobolev.toL2 (U := cube (0 : Vec d) m)).continuous
  have hh : Measurable (fun ω : ℤ → ShellField d ↦ (⟨M.nu, M.nu_pos⟩, ω) :
      (ℤ → ShellField d) → {v : ℝ // 0 < v} × (ℤ → ShellField d)) := measurable_const.prodMk measurable_id
  have hs := (ivbridge_measurable_solution (d := d) m ξ).comp_measurable hh
  exact (hc.comp_stronglyMeasurable hs).measurable.ennreal_ofReal

end QuenchedIntermittency.Moments
