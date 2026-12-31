module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Inviscid.Scaling.Viscosity
public import QuenchedIntermittency.Frozen.Defs.lowCellMoment
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Root.Defs.Expansion
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Block.Objects.Measurable
import IntermittentField.Exponents.Conventions.FaceLe.Main
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Inviscid.Cells.Structure
import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.SlopeTests
import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.UnitSample

/-! # Tests on the unit cube and the variables of the local windows

`sections/12-order.tex:494-498` (Step 8.4). A test on the unit cube is a nonnegative variable of the shells of
the unit cube which is at most the spatial average of the powers of the cell gradients: the average itself in
case (a), the truncated average in case (b). Its translates and rescalings are the variables of the local
windows, and its first two moments converge as the viscosity tends to zero. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.OrderLocalWindow

variable {d : ℕ}

/-- The spatial average on the unit cube is bounded by a constant which does not depend on the viscosity. -/
theorem exists_unit_average_le (d : ℕ) [NeZero d] {p : ℝ} (hp : 0 ≤ p) {N : ℤ} (hN : 2 ≤ N) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ν : {v : ℝ // 0 < v}) (ζ : Vec d), vecNorm ζ = 1 → ∀ ω : ℤ → ShellField d,
      (cellAvg (cellIndex d (-N) (-2)) fun y ↦
        vecNorm (matVecMul (cubeMatrix ν.2 0 0 (cube (latticePt (-N) y) (-N)) ω) ζ) ^ p) ≤ B := by
  obtain ⟨C, hC, HC⟩ := exconv_face_le d
  refine ⟨(C * (3 : ℝ) ^ (0 - -N)) ^ p, by positivity, fun ν ζ hζ ω ↦ ?_⟩
  refine ivcells_cellAvg_le (by positivity) fun y ↦ Real.rpow_le_rpow (vecNorm_nonneg _) ?_ hp
  have hy : y.1 - 0 ∈ cellIndex d (-N) (0 - 2) := by simpa only [sub_zero, zero_sub] using y.2
  have h := (HC ν.2 (show -N + 2 ≤ 0 by omega) hy ω).1 ζ
  rw [← cubeMatrix_eq_cellMatrix ν.2 (show -N + 2 ≤ 0 by omega) hy ω, TwoLevel.latticePt_zero, hζ, mul_one] at h
  exact h

/-- **The first two moments of a test converge** as the viscosity tends to zero, by dominated convergence. -/
theorem tendsto_unit_test_moments {P : Measure (ℤ → ShellField d)} [IsProbabilityMeasure P]
    {Y : {v : ℝ // 0 < v} → (ℤ → ShellField d) → ℝ} {Y₀ : (ℤ → ShellField d) → ℝ} {B : ℝ}
    (hY : ∀ ν, AEMeasurable (Y ν) P) (hB : ∀ ν ω, Y ν ω ≤ B)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun ν ↦ Y ν ω) (comap Subtype.val (𝓝[>] 0)) (𝓝 (Y₀ ω))) :
    Tendsto (fun ν ↦ ∫⁻ ω, ENNReal.ofReal (Y ν ω) ∂P) (comap Subtype.val (𝓝[>] 0))
        (𝓝 (∫⁻ ω, ENNReal.ofReal (Y₀ ω) ∂P)) ∧
      Tendsto (fun ν ↦ ∫⁻ ω, ENNReal.ofReal (Y ν ω) ^ 2 ∂P) (comap Subtype.val (𝓝[>] 0))
        (𝓝 (∫⁻ ω, ENNReal.ofReal (Y₀ ω) ^ 2 ∂P)) := by
  constructor
  · refine tendsto_lintegral_filter_of_dominated_convergence' (fun _ ↦ ENNReal.ofReal B)
      (.of_forall fun ν ↦ (hY ν).ennreal_ofReal)
      (.of_forall fun ν ↦ .of_forall fun ω ↦ ENNReal.ofReal_le_ofReal (hB ν ω)) ?_ ?_
    · rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.ofReal_ne_top
    · filter_upwards [hlim] with ω hω using (ENNReal.continuous_ofReal.tendsto _).comp hω
  · refine tendsto_lintegral_filter_of_dominated_convergence' (fun _ ↦ ENNReal.ofReal B ^ 2)
      (.of_forall fun ν ↦ (hY ν).ennreal_ofReal.pow_const 2)
      (.of_forall fun ν ↦ .of_forall fun ω ↦ pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hB ν ω)) 2) ?_ ?_
    · rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    · filter_upwards [hlim] with ω hω
      exact ((ENNReal.continuous_pow 2).tendsto _).comp ((ENNReal.continuous_ofReal.tendsto _).comp hω)

private theorem lintegral_comp_preserving {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → Ω}
    (hg : MeasurePreserving g P P) {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) :
    ∫⁻ ω, f (g ω) ∂P = ∫⁻ ω, f ω ∂P := by
  have h := lintegral_map' (g := g) (hg.map_eq.symm ▸ hf) hg.measurable.aemeasurable
  rw [hg.map_eq] at h
  exact h.symm

/-- The average over the cells of a local window is measurable with respect to the shells of the window. -/
private theorem measurable_local_average_sigmaLE [NeZero d] (M : ABKModel d) {n lp : ℤ} (hn : n ≤ lp)
    (z : Fin d → ℤ) {p : ℝ} (hp : 0 ≤ p) (ζ : Vec d) :
    Measurable[sigmaLE M (lp + 2) (cube (latticePt lp z) (lp + 2))] fun ω ↦
      lowCellMoment M.nu_pos (lp + 2) (latticePt lp z) n p (cube (latticePt lp z) lp) ω ζ := by
  let _ : MeasurableSpace (ℤ → ShellField d) := sigmaLE M (lp + 2) (cube (latticePt lp z) (lp + 2))
  have := (lowCellsOf_finite hn z).fintype
  have hcont : Continuous fun B : Mat d ↦ vecNorm (matVecMul B ζ) ^ p :=
    (show Continuous fun B : Mat d ↦ vecNorm (matVecMul B ζ) by
      unfold vecNorm matVecMul; fun_prop).rpow_const fun _ ↦ Or.inr hp
  change Measurable fun ω ↦ cellAvg (lowCellsOf n lp z) fun y ↦
    vecNorm (matVecMul (cubeMatrix M.nu_pos (lp + 2) (latticePt lp z) (cube (latticePt n y) n) ω) ζ) ^ p
  unfold cellAvg
  simp only [finsum_eq_sum_of_fintype]
  refine (Finset.measurable_fun_sum _ fun y _ ↦ hcont.measurable.comp
    (bkobj_measurable_cubeMatrix_sigmaLE M (lp + 2) (latticePt lp z) (cube_isDomain _ _).1.measurableSet ?_)).div_const _
  obtain ⟨y', hy', he⟩ := (Set.ext_iff.1 (lowCellsOf_eq_image hn z) y.1).1 y.2
  have he : y' + dcScale n lp z = y.1 := he
  rw [← he, latticePt_add_lowShift hn]
  exact ((cube_cellPartition hn (latticePt lp z)).2.1 y' hy').trans (TwoLevel.chainA_cube_subset _ (by omega))

/-- **The variables of the local windows** which correspond to a test `Y` on the unit cube at the rescaled
viscosity. They are measurable with respect to the shells of their windows, at most the average over the cells
of the window, and have the moments of `Y`. -/
theorem exists_local_variables_of_unit_test [NeZero d] (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hγ : 0 < γ) (hc : 0 < cstar) (hR : IsRotationInvariant M) {n lp N : ℤ} (hN : 2 ≤ N) (hn : n = lp + 2 - N)
    {p : ℝ} (hp : 0 ≤ p) (ζ : Vec d) {Y : (ℤ → ShellField d) → ℝ}
    (hY : Measurable[sigmaLE M 0 (closure (cube 0 0))] Y) (hY0 : ∀ ω, 0 ≤ Y ω)
    (hYle : ∀ ω, Y ω ≤ cellAvg (cellIndex d (-N) (-2)) fun y ↦ vecNorm (matVecMul
      (cubeMatrix (ivscale_viscosity γ (lp + 2) ⟨M.nu, M.nu_pos⟩).2 0 0 (cube (latticePt (-N) y) (-N)) ω) ζ) ^ p) :
    ∃ Z : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ,
      (∀ z, Measurable[sigmaLE M (lp + 2) (cube (latticePt lp z) (lp + 2))] (Z z)) ∧
      (∀ z ω, 0 ≤ Z z ω) ∧
      (∀ z ω, Z z ω ≤ lowCellMoment M.nu_pos (lp + 2) (latticePt lp z) n p (cube (latticePt lp z) lp) ω ζ) ∧
      (∀ z, ∫⁻ ω, ENNReal.ofReal (Z z ω) ∂M.P.toMeasure = ∫⁻ ω, ENNReal.ofReal (Y ω) ∂M.P.toMeasure) ∧
      ∀ z, ∫⁻ ω, ENNReal.ofReal (Z z ω) ^ 2 ∂M.P.toMeasure = ∫⁻ ω, ENNReal.ofReal (Y ω) ^ 2 ∂M.P.toMeasure := by
  subst hn
  let V (z : Fin d → ℤ) (ω : ℤ → ShellField d) : ℝ :=
    lowCellMoment M.nu_pos (lp + 2) (latticePt lp z) (lp + 2 - N) p (cube (latticePt lp z) lp) ω ζ
  have hV0 (z ω) : 0 ≤ V z ω :=
    div_nonneg (finsum_nonneg fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) (Nat.cast_nonneg _)
  have hae (z : Fin d → ℤ) : (fun ω ↦ min (Y (unitSample γ (lp + 2) (latticePt lp z) ω)) (V z ω)) =ᵐ[M.P.toMeasure]
      fun ω ↦ Y (unitSample γ (lp + 2) (latticePt lp z) ω) := by
    filter_upwards [lowCellMoment_eq_spatialAvg_unitSample M hM hγ hc hR hN ⟨M.nu, M.nu_pos⟩ z] with ω hω
    exact min_eq_left ((hYle _).trans_eq (hω p ζ).symm)
  have hYm : AEMeasurable Y M.P.toMeasure :=
    NullMeasurable.aemeasurable (hY.mono (sigmaLE_le_completedSigma M _ _) le_rfl)
  have hmp (z : Fin d → ℤ) := measurePreserving_unitSample M hM hc hR (lp + 2) (latticePt lp z)
  refine ⟨fun z ω ↦ min (Y (unitSample γ (lp + 2) (latticePt lp z) ω)) (V z ω), fun z ↦ ?_,
    fun z ω ↦ le_min (hY0 _) (hV0 z ω), fun z ω ↦ min_le_right _ _, fun z ↦ ?_, fun z ↦ ?_⟩
  · refine Measurable.min (hY.comp (measurable_unitSample_sigmaLE M hM hc hR (lp + 2) (latticePt lp z))) ?_
    exact measurable_local_average_sigmaLE M (by omega) z hp ζ
  · refine (lintegral_congr_ae ((hae z).fun_comp ENNReal.ofReal)).trans ?_
    exact lintegral_comp_preserving (hmp z) (f := fun ω ↦ ENNReal.ofReal (Y ω)) hYm.ennreal_ofReal
  · refine (lintegral_congr_ae ((hae z).fun_comp fun x ↦ ENNReal.ofReal x ^ 2)).trans ?_
    exact lintegral_comp_preserving (hmp z) (f := fun ω ↦ ENNReal.ofReal (Y ω) ^ 2) (hYm.ennreal_ofReal.pow_const 2)

end QuenchedIntermittency.OrderLocalWindow
