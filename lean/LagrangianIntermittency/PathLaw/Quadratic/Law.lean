module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
public import MatrixChaos.Frozen.Defs.brownianSL
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import SpontaneousStochasticity.Brown.Path
public import LagrangianIntermittency.PathLaw.Quadratic.Sample
import LagrangianIntermittency.Frozen.windowOf_apply
import LagrangianIntermittency.PathLaw.Triple.Law
import LagrangianIntermittency.PathLaw.Triple.Start
import LagrangianIntermittency.PathLaw.Triple.Window
import LagrangianIntermittency.Cubes.Oscillation.Measurable
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Inviscid.Cell.Cover
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.Matrix.Normed

/-!
# The limit of the start and the path (Theorem 3.18, Step 3)

`(𝔹_Qξ, X̃)` converges in law under `ℙ` to `(𝔽(λ)ξ, √2 W)` with `𝔽(λ)` and `W` independent.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Finset
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.PathLaw

open Laws.QuadVar

variable {d : ℕ}

/-- For all large `N` the start `𝔹_Qξ` has a measurable version under `ℙ`. -/
theorem llpath2_exists_start (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) (γ : ℕ → ℝ)
    (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (M : ℕ → ABKModel d)
    (hM : ∀ N, IsShellModel (M N) (γ N) cstar) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop) (ξ : Vec d) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ V : ℕ → (ℤ → ShellField d) × ContinuousPath (Vec d) → Vec d, (∀ N, Measurable (V N)) ∧
      ∀ᶠ N in atTop, (fun p : (ℤ → ShellField d) × ContinuousPath (Vec d) ↦
          matVecMul (cubeMatrix (M N).nu_pos (m N) 0
            (cube (latticePt (n N) (cellOf (n N) (p.2 0))) (n N)) p.1) ξ)
        =ᵐ[Laws.lljoint_law (M N) hd (hγ N) (m N)] V N := by
  have : NeZero d := ⟨by omega⟩
  set f : ℕ → (ℤ → ShellField d) × ContinuousPath (Vec d) → Vec d := fun N p ↦
    matVecMul (cubeMatrix (M N).nu_pos (m N) 0
      (cube (latticePt (n N) (cellOf (n N) (p.2 0))) (n N)) p.1) ξ with hf
  have hfm : ∀ᶠ N in atTop, AEMeasurable (f N) (Laws.lljoint_law (M N) hd (hγ N) (m N)) := by
    filter_upwards [hmn.eventually_ge_atTop 2] with N hN
    have hnm : n N ≤ m N - 2 := by omega
    have hmat : Measurable fun A : Mat d ↦ matVecMul A ξ := by
      unfold matVecMul
      fun_prop
    exact llpath1_aemeasurable_cells (M N) (hM N) hc hd (hγ N) hnm
      (X := fun y ω ↦ matVecMul (cubeMatrix (M N).nu_pos (m N) 0
        (cube (latticePt (n N) y) (n N)) ω) ξ) fun y hy ↦
      hmat.comp_aemeasurable (gndesc_aemeasurable_cubeMatrix (M N) (m N) 0
        (cube_isDomain (latticePt (n N) y) (n N)).1.measurableSet (liosc_cube_subset hnm hy))
  classical
  refine ⟨fun N ↦ if h : AEMeasurable (f N) (Laws.lljoint_law (M N) hd (hγ N) (m N))
    then h.mk (f N) else fun _ ↦ 0, fun N ↦ ?_, hfm.mono fun N h ↦ ?_⟩
  · dsimp only
    split_ifs with h
    exacts [h.measurable_mk, measurable_const]
  · simp only [h, dite_true]
    exact h.ae_eq_mk

/-- **The joint limit of `(𝔹_Qξ, X̃)`** under `ℙ`: the two are asymptotically independent, with
`X̃ → √2 W` on `[0, t₀]` (from `llpath1_tendsto_law_triple`). -/
theorem llpath2_tendsto_start (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (V : ℕ → (ℤ → ShellField d) × ContinuousPath (Vec d) → Vec d) (hVm : ∀ N, Measurable (V N))
    (hVae : haveI : NeZero d := ⟨by omega⟩
      ∀ᶠ N in atTop, (fun p : (ℤ → ShellField d) × ContinuousPath (Vec d) ↦
          matVecMul (cubeMatrix (M N).nu_pos (m N) 0
            (cube (latticePt (n N) (cellOf (n N) (p.2 0))) (n N)) p.1) ξ)
        =ᵐ[Laws.lljoint_law (M N) hd (hγ N) (m N)] V N)
    (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ (ν : Measure (Vec d)) (W : ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) t₀, Vec d)),
      IsProbabilityMeasure ν ∧ Measurable W ∧
      (∀ w (a : Set.Icc (0 : ℝ) t₀), W w a = w (a : ℝ).toNNReal) ∧
      ∀ h : (Vec d × C(Set.Icc (0 : ℝ) t₀, Vec d)) →ᵇ ℝ≥0,
        Tendsto (fun N ↦ ∫⁻ p, h (V N p, llpath2_window (M N) (m N) (n N) t₀ p.2)
            ∂(Laws.lljoint_law (M N) hd (hγ N) (m N))) atTop
          (𝓝 (∫⁻ z, h z ∂ν.prod
            ((Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure.map W))) := by
  have : NeZero d := ⟨by omega⟩
  have hc := hcstar.1
  set μ : ℕ → Measure ((ℤ → ShellField d) × ContinuousPath (Vec d)) := fun N ↦
    Laws.lljoint_law (M N) hd (hγ N) (m N) with hμ
  set Xh : ℕ → ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) t₀, Vec d) := fun N ↦
    llpath2_window (M N) (m N) (n N) t₀ with hXh
  have hXhm (N : ℕ) : Measurable (Xh N) := llpath2_measurable_window _ _ _ _
  set f : ℕ → (ℤ → ShellField d) × ContinuousPath (Vec d) → Vec d := fun N p ↦
    matVecMul (cubeMatrix (M N).nu_pos (m N) 0
      (cube (latticePt (n N) (cellOf (n N) (p.2 0))) (n N)) p.1) ξ with hf
  set Z : ℕ → (ℤ → ShellField d) × ContinuousPath (Vec d) → Vec d × C(Set.Icc (0 : ℝ) t₀, Vec d) :=
    fun N p ↦ (V N p, Xh N p.2) with hZ
  have hZm (N : ℕ) : Measurable (Z N) := (hVm N).prodMk ((hXhm N).comp measurable_snd)
  -- the limit law
  set F : Ω₀ → Mat d := ⇑(MatrixChaos.brownianSL hG₀ lam.toNNReal) with hF
  set BW : Measure (ContinuousPath (Vec d)) :=
    (Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure with hBW
  have : IsProbabilityMeasure BW := (Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).2
  set W : ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) t₀, Vec d) := fun w ↦
    windowOf 0 t₀ 1 fun t ↦ w t with hWd
  have hW : Measurable W := by
    have h := llpath1_measurable_window (d := d) t₀ 1 1 0
    simp only [one_smul, sub_zero] at h
    exact h
  have hWv (w : ContinuousPath (Vec d)) (s : Set.Icc (0 : ℝ) t₀) : W w s = w (s : ℝ).toNNReal := by
    have h : Continuous fun s : Set.Icc (0 : ℝ) t₀ ↦ w ((s : ℝ) * 1).toNNReal :=
      (map_continuous w).comp (continuous_real_toNNReal.comp
        (continuous_subtype_val.mul continuous_const))
    rw [hWd]
    dsimp only
    rw [windowOf_apply h, mul_one]
  have hFm : AEMeasurable (fun ω₀ ↦ matVecMul (F ω₀) ξ) P₀ := by
    have hmat : Continuous fun A : Matrix (Fin d) (Fin d) ℝ ↦ matVecMul A ξ := by
      refine continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦ ?_
      exact (continuous_id.matrix_elem i j).mul continuous_const
    exact (hmat.comp_aestronglyMeasurable
      (MatrixChaos.brownianSL hG₀ lam.toNNReal).aestronglyMeasurable).aemeasurable
  set ν : Measure (Vec d) := P₀.map (fun ω₀ ↦ matVecMul (F ω₀) ξ) with hν
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hFm).2 inferInstance
  refine ⟨ν, W, this, hW, hWv, ?_⟩
  intro h
  have hcont : Continuous fun q : Mat d × Mat d × C(Set.Icc (0 : ℝ) t₀, Vec d) ↦
      (matVecMul q.1 ξ, q.2.2) := by
    refine Continuous.prodMk ?_ continuous_snd.snd
    refine continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦ ?_
    exact (continuous_fst.matrix_elem i j).mul continuous_const
  have h3 := llpath1_tendsto_law_triple d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hmn hϱ lam
    hlam hlim t₀ ht₀ Ω₀ P₀ G₀ hG₀ (h.compContinuous ⟨_, hcont⟩)
  have hhm : Measurable fun z ↦ (h z : ℝ≥0∞) := h.continuous.measurable.coe_nnreal_ennreal
  have hlimit : ∫⁻ z, h z ∂ν.prod (BW.map W) =
      ∫⁻ ω₀, ∫⁻ w, h (matVecMul (F ω₀) ξ, W w) ∂BW ∂P₀ := by
    have : IsProbabilityMeasure (BW.map W) :=
      (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
    rw [lintegral_prod _ hhm.aemeasurable, hν,
      lintegral_map' hhm.lintegral_prod_right'.aemeasurable hFm]
    refine lintegral_congr fun ω₀ ↦ ?_
    exact lintegral_map (f := fun y ↦ (h (matVecMul (F ω₀) ξ, y) : ℝ≥0∞))
      (hhm.comp measurable_prodMk_left) hW
  rw [hlimit]
  refine h3.congr' (hVae.mono fun N hN ↦ ?_)
  refine (Laws.lljoint_lagExpect_congr_ae (M N) (hM N) hc hd (hγ N) (m N)
    (H := fun ω w ↦ (h (Z N (ω, w)) : ℝ≥0∞)) ?_).trans
    (Laws.lljoint_lagExpect_eq (M N) (hM N) hc hd (hγ N) (m N)
      (G := fun ω w ↦ (h (Z N (ω, w)) : ℝ≥0∞)) (hhm.comp (hZm N)))
  filter_upwards [hN] with p hp
  change (h (f N p, Xh N p.2) : ℝ≥0∞) = h (V N p, Xh N p.2)
  rw [show f N p = V N p from hp]

end LagrangianIntermittency.PathLaw
