module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import AnomalousScaling.Prelim.Pullback.Environment
public import IntermittentField.Inviscid.Scaling.Viscosity
public import QuenchedIntermittency.Frozen.Defs.lowCellMoment
public import QuenchedIntermittency.Frozen.Defs.spatialAvg
public import SpontaneousStochasticity.Shell.Actions
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Cells
import AnomalousScaling.SecondOrder.Slopes.Translate
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.Window.Objects
import AnomalousScaling.Weighted.BaseEvent.Locality
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Inviscid.Bridge.Cutoff
import IntermittentField.Inviscid.Bridge.Diffusivity
import IntermittentField.Inviscid.Cells.Struct
import IntermittentField.Inviscid.Cells.Structure
import IntermittentField.Inviscid.Scaling.Cells
import QuenchedIntermittency.Window.Lower.Main.Law

/-! # A local window seen on the unit cube

`sections/12-order.tex:498` (Step 8.4): the variable of the local window `x + □_s` is the variable of the unit
cube for the translated and rescaled shells and the viscosity `3 ^ (-γ s) ν`. The rescaling preserves the law,
maps the shells of the unit cube to those of the window, and carries the average over the cells. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped Pointwise Matrix.Norms.Elementwise

namespace QuenchedIntermittency.OrderLocalWindow

variable {d : ℕ}

/-- The shells of the window `x + □_s`, translated and rescaled to the unit cube. -/
@[expose] noncomputable def unitSample (γ : ℝ) (s : ℤ) (x : Vec d) (ω : ℤ → ShellField d) : ℤ → ShellField d :=
  Shell.dilate γ s (envPull 1 x ω)

theorem unitSample_apply (γ : ℝ) (s : ℤ) (x : Vec d) (ω : ℤ → ShellField d) (k : ℤ) (y : Vec d) :
    unitSample γ s x ω k y = (3 : ℝ) ^ (-γ * (s : ℝ)) • ω (k + s) ((3 : ℝ) ^ s • y + x) := by
  rw [unitSample, Shell.dilate_apply, SecondOrder.so_envPull_one_apply]

/-- The rescaled shells have the law of the shells. -/
theorem measurePreserving_unitSample (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hR : IsRotationInvariant M) (s : ℤ) (x : Vec d) :
    MeasurePreserving (unitSample γ s x) M.P.toMeasure M.P.toMeasure :=
  (Shell.measurePreserving_dilate (ivbridge_shellLaw M hM hc) s).comp
    ⟨measurable_envPull 1 x, map_envPull M hR (one_mem _) x⟩

/-- The evaluation of a shell at a point of the closure of `U` is measurable with respect to the shells on
`U`. -/
private theorem measurable_eval_closure (M : ABKModel d) {l k : ℤ} (hk : k ≤ l) {U : Set (Vec d)} {x : Vec d}
    (hx : x ∈ closure U) : Measurable[sigmaLE M l U] fun ω : ℤ → ShellField d ↦ ω k x := by
  let _ : MeasurableSpace (ℤ → ShellField d) := sigmaLE M l U
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 hx
  have h (j : ℕ) : Measurable fun ω : ℤ → ShellField d ↦ ω k (y j) :=
    Measurable.of_comap_le (le_trans (le_iSup₂_of_le k hk (le_iSup₂ (f := fun x (_ : x ∈ U) ↦
      MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance) _ (hy j))) le_sup_left)
  refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_
  exact measurable_of_tendsto_metrizable
    (fun r ↦ (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (h r)))
    (tendsto_pi_nhds.2 fun ω ↦ (((ω k).1.1.continuous.matrix_elem i j).tendsto x).comp hlim)

/-- A variable of the shells of the closed unit cube, read at the rescaled shells, is a variable of the
shells of the window. -/
theorem measurable_unitSample_sigmaLE (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hR : IsRotationInvariant M) (s : ℤ) (x : Vec d) :
    Measurable[sigmaLE M s (cube x s), sigmaLE M 0 (closure (cube 0 0))] (unitSample γ s x) := by
  have hmp := measurePreserving_unitSample M hM hc hR s x
  refine measurable_iff_comap_le.2 ?_
  have hnull {t : Set (ℤ → ShellField d)} (ht : M.P.toMeasure t = 0) : MeasurableSet[sigmaLE M s (cube x s)] t :=
    (show MeasurableSpace.generateFrom {t | M.P.toMeasure t = 0} ≤ sigmaLE M s (cube x s) from le_sup_right) _
      (MeasurableSpace.measurableSet_generateFrom ht)
  change MeasurableSpace.comap _ (_ ⊔ MeasurableSpace.generateFrom {t | M.P.toMeasure t = 0}) ≤ _
  rw [MeasurableSpace.comap_sup]
  refine sup_le ?_ ?_
  · simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    refine iSup₂_le fun k hk ↦ iSup₂_le fun y hy ↦ measurable_iff_comap_le.1 ?_
    have hy' : (3 : ℝ) ^ s • y + x ∈ closure (cube x s) := by
      have hc : Continuous fun y : Vec d ↦ (3 : ℝ) ^ s • y + x := by fun_prop
      refine map_mem_closure (f := fun y : Vec d ↦ (3 : ℝ) ^ s • y + x) hc hy fun w hw ↦ ?_
      have h : (3 : ℝ) ^ s • w ∈ cube (0 : Vec d) s := by
        have h := Set.smul_mem_smul_set (a := (3 : ℝ) ^ s) hw
        rwa [ivcells_smul_cube, smul_zero, zero_add] at h
      rw [TwoLevel.chain_cube_eq_pi] at h ⊢
      intro i hi
      have h' := h i hi
      simp only [Pi.zero_apply, Set.mem_Ioo] at h'
      exact ⟨by simp only [Pi.add_apply]; linarith only [h'.1], by simp only [Pi.add_apply]; linarith only [h'.2]⟩
    have e : (fun ω : ℤ → ShellField d ↦ ω k y) ∘ unitSample γ s x =
        fun ω ↦ (3 : ℝ) ^ (-γ * (s : ℝ)) • ω (k + s) ((3 : ℝ) ^ s • y + x) :=
      funext fun ω ↦ unitSample_apply γ s x ω k y
    rw [e]
    exact (measurable_const_smul _).comp (measurable_eval_closure M (show k + s ≤ s by omega) hy')
  · rw [MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hnull (hmp.quasiMeasurePreserving.preimage_null ht)

/-- One cell of the window and its rescaled image. -/
private theorem cubeMatrix_unitSample [NeZero d] (M : ABKModel d) (hγ : 0 < M.gamma) {lp N : ℤ} (hN : 2 ≤ N)
    (ν : {v : ℝ // 0 < v}) (z i : Fin d → ℤ) (hi : i ∈ cellIndex d (lp + 2 - N) lp) {ω : ℤ → ShellField d}
    (hω : envPull 1 (latticePt lp z) ω ∈ ivbridge_regEvent M) :
    cubeMatrix ν.2 (lp + 2) (latticePt lp z) (cube (latticePt lp z + latticePt (lp + 2 - N) i) (lp + 2 - N)) ω =
      cubeMatrix (ivscale_viscosity M.gamma (lp + 2) ν).2 0 0 (cube (latticePt (-N) i) (-N))
        (unitSample M.gamma (lp + 2) (latticePt lp z) ω) := by
  obtain ⟨n, hn⟩ : ∃ n, n = lp + 2 - N := ⟨_, rfl⟩
  rw [← hn] at hi ⊢
  have hnl : n ≤ lp := by omega
  have hl : n + 2 ≤ lp + 2 := by omega
  have hi₀ : i - 0 ∈ cellIndex d n (lp + 2 - 2) := by simpa only [sub_zero, add_sub_cancel_right] using hi
  have hi₁ : dcScale n lp z + i - dcScale n lp z ∈ cellIndex d n (lp + 2 - 2) := by
    simpa only [add_sub_cancel_left, add_sub_cancel_right] using hi
  have h₁ : cubeMatrix ν.2 (lp + 2) (latticePt lp z) (cube (latticePt lp z + latticePt n i) n) ω =
      cubeMatrix ν.2 (lp + 2) 0 (cube (latticePt n i) n) (envPull 1 (latticePt lp z) ω) := by
    have ha := cubeMatrix_eq_cellMatrix ν.2 hl hi₁ ω
    have hb := cubeMatrix_eq_cellMatrix ν.2 hl hi₀ (envPull 1 (latticePt n (dcScale n lp z)) ω)
    rw [cellMatrix_translate ν.2 hl (dcScale n lp z) hi₀ hi₁ ω] at ha
    rw [TwoLevel.latticePt_zero] at hb
    rw [← latticePt_dcScale hnl z, ← latticePt_add]
    exact ha.trans hb.symm
  have hi₂ : i ∈ cellIndex d (-N) (-2) := by
    rw [show (-N : ℤ) = n - (lp + 2) by omega, ← ivcells_cellIndex_shift n (lp + 2) (-2)]
    rwa [show -2 + (lp + 2) = lp by ring]
  have h₂ := ivscale_cubeMatrix M hγ hω 0 (lp + 2) ν (ivcells_cell_subset (by omega : -N ≤ -2) hi₂)
  have hlat : (3 : ℝ) ^ (lp + 2) • latticePt (-N) i = latticePt n i := by
    unfold latticePt
    rw [smul_smul, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), show lp + 2 + -N = n by omega]
  rw [ivcells_smul_cube, hlat, show -N + (lp + 2) = n by omega, zero_add] at h₂
  exact h₁.trans h₂

/-- **The average over the cells of a local window** is almost surely the spatial average on the unit cube
at the rescaled shells and viscosity. -/
theorem lowCellMoment_eq_spatialAvg_unitSample (M : ABKModel d) [NeZero d] {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (hγ : 0 < γ) (hc : 0 < cstar) (hR : IsRotationInvariant M) {lp N : ℤ} (hN : 2 ≤ N)
    (ν : {v : ℝ // 0 < v}) (z : Fin d → ℤ) :
    ∀ᵐ ω ∂M.P.toMeasure, ∀ (p : ℝ) (ζ : Vec d),
      lowCellMoment ν.2 (lp + 2) (latticePt lp z) (lp + 2 - N) p (cube (latticePt lp z) lp) ω ζ =
        spatialAvg { M with nu := (ivscale_viscosity γ (lp + 2) ν).1
                            nu_pos := (ivscale_viscosity γ (lp + 2) ν).2 } p 0 (-N) (by omega) ζ
          (unitSample γ (lp + 2) (latticePt lp z) ω) := by
  have hprop := ivbridge_regEvent_properties M hM hc
  have hae : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ ivbridge_regEvent M := by
    rw [ae_iff]; exact (prob_compl_eq_zero_iff hprop.1).2 hprop.2.1
  have hmp : MeasurePreserving (envPull (d := d) 1 (latticePt lp z)) M.P.toMeasure M.P.toMeasure :=
    ⟨measurable_envPull 1 _, map_envPull M hR (one_mem _) _⟩
  obtain ⟨rfl, -, -⟩ := hM
  filter_upwards [hmp.quasiMeasurePreserving.ae hae] with ω hω p ζ
  rw [Window.qiwinlowB_local_average ν.2 (by omega)]
  have hset : cellIndex d (lp + 2 - N) lp = cellIndex d (-N) (0 - 2) := by
    have h := ivcells_cellIndex_shift (d := d) (lp + 2 - N) (lp + 2) (0 - 2)
    rwa [show (0 : ℤ) - 2 + (lp + 2) = lp by ring, show lp + 2 - N - (lp + 2) = -N by ring] at h
  exact ivcells_cellAvg_congr hset fun i ↦ by rw [cubeMatrix_unitSample M hγ hN ν z i.1 i.2 hω]

end QuenchedIntermittency.OrderLocalWindow
