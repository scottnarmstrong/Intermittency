module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.pathDissipation
public import LagrangianIntermittency.Frozen.Defs.pathIncrement
public import MatrixChaos.Frozen.Defs.brownianSL
public import SpontaneousStochasticity.Brown.Path
public import LagrangianIntermittency.Frozen.Defs.lagExpect
public import LagrangianIntermittency.Frozen.Defs.windowOf
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Translated.Polar
import LagrangianIntermittency.Cubes.Oscillation.Measurable
import LagrangianIntermittency.Frozen.windowOf_apply
import LagrangianIntermittency.Laws.Joint.Weak
import LagrangianIntermittency.Laws.Joint.Window
import LagrangianIntermittency.PathLaw.Bind.Law
import LagrangianIntermittency.PathLaw.Quadratic.Inputs
import LagrangianIntermittency.PathLaw.Quadratic.Main
import LagrangianIntermittency.PathLaw.Quadratic.Sample
import LagrangianIntermittency.PathLaw.Triple.Affine
import LagrangianIntermittency.PathLaw.Triple.Law
import LagrangianIntermittency.PathLaw.Triple.Start
import LagrangianIntermittency.PathLaw.Triple.Window
import LagrangianIntermittency.Paths.Measurable.Solution
import LagrangianIntermittency.Process.Quadratic.Dissipation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The law along the path (Theorem 3.18, `01-statements.tex:366–380`)

The continuity of the dissipation window, the limit of `(𝔹_Q, 𝕐_Q, X̃)` and `e.L.affine` are proved in
`PathLaw/Triple/` and `PathLaw/Quadratic/`; `e.L.law` follows from the limit of the triple by the continuous
mapping theorem and Slutsky's lemma (11:73).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

noncomputable section

open scoped Classical in
/-- Theorem 3.18 (`01-statements.tex:366–380`), the law along the path. For `t₀ > 0`, with
`X̃_s = 3^{−n}(X_{sτ_n∧T} − X_0)`, `𝖬̃_s = 3^{−n}𝖬_{sτ_n}`, `Ã_s = 3^{−2n}A_{sτ_n}` on `[0,t₀]`
(`e.L.rescaled`, `T = T(□_m)`, `u = u_m[ξ]`, `A` with AZ's representative `solutionGrad` of `∇u`): the
dissipation window is a genuine element of `C([0,t₀])` almost surely (first clause); (a)
`(𝔹_Q, 𝕐_Q, X̃) → (F_λ, e^{−λ}F_λᵗF_λ, √2 W)` in law, `W` independent of `F_λ`; (b) `e.L.affine` in
probability; and `e.L.law`: `(𝔹_Q, 𝕐_Q, X̃, 𝖬̃, Ã) → (F_λ, e^{−λ}F_λᵗF_λ, √2W, √2 F_λξ·W, (2s|F_λξ|²)_s)` in
law. -/
theorem tendsto_law_path (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    haveI : NeZero d := ⟨by omega⟩
    let E : ℕ → ((ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0∞) → ℝ≥0∞ := fun N G ↦
      lagExpect (M N) hd (hγ N) (m N) G
    let τ : ℕ → ℝ := fun N ↦ diffusiveTime (M N) (n N)
    let U : ℕ → Set (Vec d) := fun N ↦ cube 0 (m N)
    let u : ℕ → (ℤ → ShellField d) → Vec d → ℝ := fun N ↦ continuousSolution (M N) (m N) ξ
    let g : ℕ → (ℤ → ShellField d) → Vec d → Vec d := fun N ω ↦
      solutionGrad (cube 0 (m N)) (cube_isDomain 0 (m N)) (coeffField (M N).nu (m N) ω)
        (coeffField_isUniformlyElliptic (M N).nu_pos (m N) ω (cube_isDomain 0 (m N)).2.1) ξ 0
    let Q : ℕ → ContinuousPath (Vec d) → Set (Vec d) := fun N w ↦
      cube (latticePt (n N) (cellOf (n N) (w 0))) (n N)
    let B : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → Mat d := fun N ω w ↦
      cubeMatrix (M N).nu_pos (m N) 0 (Q N w) ω
    let Y : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → Mat d := fun N ω w ↦
      energyTensor (M N) (m N) (Q N w) ω
    let Xt : ℕ → ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) t₀, Vec d) := fun N w ↦
      windowOf 0 t₀ (τ N) fun t ↦ (3 : ℝ) ^ (-n N) • (w (stoppedTime (U N) t w) - w 0)
    let Mt : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) t₀, ℝ) :=
      fun N ω w ↦ windowOf 0 t₀ (τ N) fun t ↦ (3 : ℝ) ^ (-n N) * pathIncrement (U N) (u N ω) t w
    let Af : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0 → ℝ := fun N ω w t ↦
      (3 : ℝ) ^ (-(2 * n N)) * (pathDissipation (U N) (M N).nu (g N ω) t w).toReal
    let At : ℕ → (ℤ → ShellField d) → ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) t₀, ℝ) :=
      fun N ω w ↦ windowOf 0 t₀ (τ N) (Af N ω w)
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
      let F : Ω₀ → Mat d := MatrixChaos.brownianSL hG₀ lam.toNNReal
      let BW : Measure (ContinuousPath (Vec d)) :=
        (Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure
      let W : ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) t₀, Vec d) := fun w ↦
        windowOf 0 t₀ 1 fun t ↦ w t
      (∀ N, E N (fun ω w ↦ if Continuous (fun s : Set.Icc (0 : ℝ) t₀ ↦
          Af N ω w ((s : ℝ) * τ N).toNNReal) then 1 else 0) = 1) ∧
      (∀ f : (Mat d × Mat d × C(Set.Icc (0 : ℝ) t₀, Vec d)) →ᵇ ℝ≥0,
        Tendsto (fun N ↦ E N fun ω w ↦ f (B N ω w, Y N ω w, Xt N w)) atTop
          (𝓝 (∫⁻ ω₀, ∫⁻ w, f (F ω₀, Real.exp (-lam) • ((F ω₀).transpose * F ω₀), W w) ∂BW
            ∂P₀))) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ E N fun ω w ↦
          if ENNReal.ofReal ε < ⨆ s ∈ Set.Icc (0 : ℝ) t₀, ENNReal.ofReal
              |(3 : ℝ) ^ (-n N) * pathIncrement (U N) (u N ω) (s * τ N).toNNReal w -
                vecDot (matVecMul (B N ω w) ξ) ((3 : ℝ) ^ (-n N) •
                  (w (stoppedTime (U N) (s * τ N).toNNReal w) - w 0))|
          then 1 else 0) atTop (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ E N fun ω w ↦
          if ENNReal.ofReal ε < ⨆ s ∈ Set.Icc (0 : ℝ) t₀, ENNReal.ofReal
              |Af N ω w (s * τ N).toNNReal - 2 * s * vecNormSq (matVecMul (B N ω w) ξ)|
          then 1 else 0) atTop (𝓝 0)) ∧
      ∀ f : (Mat d × Mat d × C(Set.Icc (0 : ℝ) t₀, Vec d) × C(Set.Icc (0 : ℝ) t₀, ℝ) ×
          C(Set.Icc (0 : ℝ) t₀, ℝ)) →ᵇ ℝ≥0,
        Tendsto (fun N ↦ E N fun ω w ↦ f (B N ω w, Y N ω w, Xt N w, Mt N ω w, At N ω w)) atTop
          (𝓝 (∫⁻ ω₀, ∫⁻ w, f (F ω₀, Real.exp (-lam) • ((F ω₀).transpose * F ω₀), W w,
              windowOf 0 t₀ 1 (fun t ↦ vecDot (matVecMul (F ω₀) ξ) (w t)),
              windowOf 0 t₀ 1 (fun t ↦ 2 * (t : ℝ) * vecNormSq (matVecMul (F ω₀) ξ))) ∂BW
            ∂P₀)) :=
  by
  have : NeZero d := ⟨by omega⟩
  intro E τ U u g Q B Y Xt Mt Af At Ω₀ _ P₀ _ G₀ hG₀ F BW W
  have hc := hcstar.1
  have h1 := PathLaw.llpath2_continuous_window d hd cstar hcstar γ hγ M hM m n ξ hξ t₀
  have h2 := PathLaw.llpath1_tendsto_law_triple d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hmn hϱ
    lam hlam hlim t₀ ht₀ Ω₀ P₀ G₀ hG₀
  have h3 := PathLaw.llpath1_tendsto_affine d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hmn hϱ
    lam hlim ξ hξ t₀ ht₀
  have h4 := PathLaw.llpath2_tendsto_dissipation d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hmn
    hϱ lam hlam hlim ξ hξ t₀ ht₀ Ω₀ P₀ G₀ hG₀
  refine ⟨h1, h2, h3, h4, fun f ↦ ?_⟩
  -- 11:73, continuous mapping and Slutsky, on the tail of the sequence on which `n ≤ m - 2`
  have : BorelSpace (Mat d) :=
    ⟨(inferInstance : BorelSpace (Fin d → Fin d → ℝ)).measurable_eq⟩
  have : SecondCountableTopology (Mat d) :=
    (inferInstance : SecondCountableTopology (Fin d → Fin d → ℝ))
  have : IsProbabilityMeasure BW := (Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hmn.eventually_ge_atTop 2)
  refine (tendsto_add_atTop_iff_nat N₀).1 ?_
  have hshift : Tendsto (fun k : ℕ ↦ k + N₀) atTop atTop := tendsto_add_atTop_nat N₀
  have hnm : ∀ k, n (k + N₀) ≤ m (k + N₀) - 2 := fun k ↦ by
    have := hN₀ (k + N₀) (by omega)
    omega
  set μ : ℕ → Measure ((ℤ → ShellField d) × ContinuousPath (Vec d)) := fun k ↦
    Laws.lljoint_law (M (k + N₀)) hd (hγ (k + N₀)) (m (k + N₀)) with hμ
  have : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦
    Laws.lljoint_isProbabilityMeasure _ (hM _) hc hd (hγ _) _
  choose G hG hGae using fun N ↦ PathLaw.llpath2_exists_grad (M N) (m N) ξ
  -- the random variables on (shells, path)
  set BY : ℕ → (ℤ → ShellField d) × ContinuousPath (Vec d) → Mat d × Mat d := fun k p ↦
    (B (k + N₀) p.1 p.2, Y (k + N₀) p.1 p.2) with hBY
  have hBYm : ∀ k, AEMeasurable (BY k) (μ k) := fun k ↦ by
    refine PathLaw.llpath1_aemeasurable_cells (M (k + N₀)) (hM _) hc hd (hγ _) (hnm k)
      (X := fun y ω ↦ (cubeMatrix (M (k + N₀)).nu_pos (m (k + N₀)) 0
          (cube (latticePt (n (k + N₀)) y) (n (k + N₀))) ω,
        energyTensor (M (k + N₀)) (m (k + N₀)) (cube (latticePt (n (k + N₀)) y) (n (k + N₀))) ω))
      fun y hy ↦ ?_
    have hsub := liosc_cube_subset (hnm k) hy
    refine (gndesc_aemeasurable_cubeMatrix _ _ 0 (cube_isDomain _ _).1.measurableSet hsub).prodMk
      (Measurable.aemeasurable ?_)
    exact measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun b ↦
      gncells_measurable_energyTensor _ _ _ _ hsub a b
  have hXtm : ∀ k, Measurable fun p : (ℤ → ShellField d) × ContinuousPath (Vec d) ↦
      Xt (k + N₀) p.2 := fun k ↦
    (PathLaw.llpath2_measurable_window (M (k + N₀)) (m (k + N₀)) (n (k + N₀)) t₀).comp
      measurable_snd
  set Mp : ℕ → (ℤ → ShellField d) × ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) t₀, ℝ) :=
    fun k p ↦ Mt (k + N₀) p.1 p.2 with hMp
  have hMc : ∀ (N : ℕ) (ω : ℤ → ShellField d) (w : ContinuousPath (Vec d)),
      Continuous fun s : Set.Icc (0 : ℝ) t₀ ↦
        (3 : ℝ) ^ (-n N) * pathIncrement (U N) (u N ω) ((s : ℝ) * τ N).toNNReal w := fun N ω w ↦
    continuous_const.mul (((Paths.isContinuousRep_continuousSolution (M N) (m N) ξ ω).1.comp
      (w.continuous.comp ((PathLaw.llpath1_continuous_stoppedTime _ w).comp
        (continuous_real_toNNReal.comp
          (continuous_subtype_val.mul continuous_const))))).sub continuous_const)
  have hMm : ∀ k, Measurable (Mp k) := fun k ↦
    Laws.lljoint_measurable_windowOf
      (f := fun (p : (ℤ → ShellField d) × ContinuousPath (Vec d)) t ↦
        (3 : ℝ) ^ (-n (k + N₀)) *
          pathIncrement (U (k + N₀)) (u (k + N₀) p.1) t p.2)
      (fun t ↦ PathLaw.llpath2_measurable_X (M (k + N₀)) (m (k + N₀)) ξ _ t)
      fun p ↦ hMc _ p.1 p.2
  -- the dissipation, with the jointly Borel representative of `∇u`
  set Ap : ℕ → (ℤ → ShellField d) × ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) t₀, ℝ) :=
    fun k p ↦ windowOf 0 t₀ (τ (k + N₀)) fun t ↦
      PathLaw.llpath2_A (M (k + N₀)) (m (k + N₀)) (G (k + N₀)) ((3 : ℝ) ^ (-n (k + N₀))) t p
    with hAp
  have hAc : ∀ k, ∀ᵐ p ∂μ k, Continuous fun s : Set.Icc (0 : ℝ) t₀ ↦
      PathLaw.llpath2_A (M (k + N₀)) (m (k + N₀)) (G (k + N₀)) ((3 : ℝ) ^ (-n (k + N₀)))
        ((s : ℝ) * τ (k + N₀)).toNNReal p := fun k ↦ by
    filter_upwards [PathLaw.llpath2_ae_finite (M (k + N₀)) (hM _) hc hd (hγ _) (m (k + N₀)) ξ hξ
      (hG _) (hGae _)] with p hp
    have hg : Measurable (G (k + N₀) p.1) := (hG _).comp measurable_prodMk_left
    have hcont := (Process.ljmartB_adapted_A (cube_isDomain (0 : Vec d) (m (k + N₀))).1
      (M (k + N₀)).nu hg).2.2 p.2 hp
    exact (continuous_const.mul (ENNReal.continuousOn_toReal.comp_continuous hcont
      fun t ↦ (hp t).ne)).comp
      (continuous_real_toNNReal.comp (continuous_subtype_val.mul continuous_const))
  have hAm : ∀ k, AEMeasurable (Ap k) (μ k) := fun k ↦
    Laws.lljoint_aemeasurable_windowOf
      (fun t ↦ (PathLaw.llpath2_measurable_A (M (k + N₀)) (m (k + N₀)) (hG _) _ t).aemeasurable)
      (hAc k)
  -- the limit of the triple under the joint law
  set X : ℕ → (ℤ → ShellField d) × ContinuousPath (Vec d) →
      Mat d × Mat d × C(Set.Icc (0 : ℝ) t₀, Vec d) := fun k p ↦
    ((BY k p).1, (BY k p).2, Xt (k + N₀) p.2) with hX
  have hXm : ∀ k, AEMeasurable (X k) (μ k) := fun k ↦
    (hBYm k).fst.prodMk ((hBYm k).snd.prodMk (hXtm k).aemeasurable)
  set ψ : Ω₀ × ContinuousPath (Vec d) → Mat d × Mat d × C(Set.Icc (0 : ℝ) t₀, Vec d) := fun q ↦
    (F q.1, Real.exp (-lam) • ((F q.1).transpose * F q.1), W q.2) with hψ
  have hW : Measurable W := by
    have h := PathLaw.llpath1_measurable_window (d := d) t₀ 1 1 0
    simp only [one_smul, sub_zero] at h
    exact h
  have hψm : AEMeasurable ψ (P₀.prod BW) := by
    have hF : AEStronglyMeasurable F P₀ :=
      (MatrixChaos.brownianSL hG₀ lam.toNNReal).aestronglyMeasurable
    have hY : Continuous fun A : Mat d ↦ Real.exp (-lam) • (A.transpose * A) := by fun_prop
    exact (hF.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      (((hY.comp_aestronglyMeasurable hF).aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).prodMk (hW.comp measurable_snd).aemeasurable)
  set ν := (P₀.prod BW).map ψ with hν
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hψm).2 inferInstance
  have hlaw : ∀ h : (Mat d × Mat d × C(Set.Icc (0 : ℝ) t₀, Vec d)) →ᵇ ℝ≥0,
      Tendsto (fun k ↦ ∫⁻ p, h (X k p) ∂μ k) atTop (𝓝 (∫⁻ x, h x ∂ν)) := fun h ↦ by
    have hhm : Measurable fun x ↦ (h x : ℝ≥0∞) := h.continuous.measurable.coe_nnreal_ennreal
    have hlimit : ∫⁻ x, h x ∂ν = ∫⁻ ω₀, ∫⁻ w, h (ψ (ω₀, w)) ∂BW ∂P₀ := by
      rw [hν, lintegral_map' hhm.aemeasurable hψm]
      exact lintegral_prod _ (hhm.comp_aemeasurable hψm)
    rw [hlimit]
    refine ((h2 h).comp hshift).congr fun k ↦ ?_
    exact PathLaw.llpath1_lagExpect_eq (M (k + N₀)) (hM _) hc hd (hγ _) (m (k + N₀))
      (G := fun ω w ↦ (h (X k (ω, w)) : ℝ≥0∞)) (hhm.comp_aemeasurable (hXm k))
  -- continuous mapping
  set Φ := PathLaw.lllaw_map ξ t₀ with hΦ
  have hΦc : Continuous Φ := PathLaw.lllaw_continuous_map ξ t₀
  have hmap := Laws.lljoint_tendsto_comp (μ := μ) hXm hlaw hΦc.measurable
    (ae_of_all _ fun x ↦ hΦc.continuousAt)
  -- Slutsky's lemma with `e.L.affine`
  set Z : ℕ → (ℤ → ShellField d) × ContinuousPath (Vec d) → _ := fun k p ↦
    ((BY k p).1, (BY k p).2, Xt (k + N₀) p.2, Mp k p, Ap k p) with hZ
  have hZm : ∀ k, AEMeasurable (Z k) (μ k) := fun k ↦
    (hBYm k).fst.prodMk ((hBYm k).snd.prodMk ((hXtm k).aemeasurable.prodMk
      ((hMm k).aemeasurable.prodMk (hAm k))))
  have hclose : ∀ ε > 0, Tendsto (fun k ↦ μ k {p | ε < dist (Φ (X k p)) (Z k p)}) atTop
      (𝓝 0) := by
    intro ε hε
    have hΦX : ∀ k, AEMeasurable (fun p ↦ Φ (X k p)) (μ k) := fun k ↦
      hΦc.measurable.comp_aemeasurable (hXm k)
    have hM0 : Tendsto (fun k ↦ μ k {p | ε < dist (Mp k p) (Φ (X k p)).2.2.2.1}) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((h3 ε hε).comp hshift) (fun _ ↦ zero_le) fun k ↦ ?_
      refine PathLaw.lllaw_measure_dist_le (M (k + N₀)) (hM _) hc hd (hγ _) (m (k + N₀))
        (hMm k).aemeasurable (hΦX k).snd.snd.snd.fst
        (fun ω w s ↦ (3 : ℝ) ^ (-n (k + N₀)) *
          pathIncrement (U (k + N₀)) (u (k + N₀) ω) (s * τ (k + N₀)).toNNReal w -
          vecDot (matVecMul (B (k + N₀) ω w) ξ) ((3 : ℝ) ^ (-n (k + N₀)) •
            (w (stoppedTime (U (k + N₀)) (s * τ (k + N₀)).toNNReal w) - w 0)))
        (ae_of_all _ fun p s ↦ ?_) hε.le
      exact congrArg₂ (· - ·) (windowOf_apply (hMc _ p.1 p.2) s)
        (congrArg (vecDot (matVecMul (B (k + N₀) p.1 p.2) ξ))
          (PathLaw.llpath2_window_apply (M (k + N₀)) (m (k + N₀)) (n (k + N₀)) t₀ p.2 s))
    have hA0 : Tendsto (fun k ↦ μ k {p | ε < dist (Ap k p) (Φ (X k p)).2.2.2.2}) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((h4 ε hε).comp hshift) (fun _ ↦ zero_le) fun k ↦ ?_
      refine (PathLaw.lllaw_measure_dist_le (M (k + N₀)) (hM _) hc hd (hγ _) (m (k + N₀))
        (hAm k) (hΦX k).snd.snd.snd.snd
        (fun ω w s ↦ PathLaw.llpath2_A (M (k + N₀)) (m (k + N₀)) (G (k + N₀))
            ((3 : ℝ) ^ (-n (k + N₀))) (s * τ (k + N₀)).toNNReal (ω, w) -
          2 * s * vecNormSq (matVecMul (B (k + N₀) ω w) ξ))
        ((hAc k).mono fun p hp s ↦ congrArg₂ (· - ·) (windowOf_apply hp s) rfl) hε.le).trans_eq ?_
      simp only [Function.comp_apply, PathLaw.llpath2_A,
        ← LagrangianIntermittency.PathLaw.llpath2_scale_sq]
      exact (PathLaw.llpath2_lagExpect_grad (M (k + N₀)) (hM _) hc hd (hγ _) (m (k + N₀)) ξ hξ
        (hG _) (hGae _) fun ω w D ↦ if ENNReal.ofReal ε < ⨆ s ∈ Set.Icc (0 : ℝ) t₀, ENNReal.ofReal
          |((3 : ℝ) ^ (-n (k + N₀))) ^ 2 * (D (s * τ (k + N₀)).toNNReal).toReal -
            2 * s * vecNormSq (matVecMul (B (k + N₀) ω w) ξ)| then 1 else 0).symm
    have hsum := hM0.add hA0
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
      fun k ↦ (measure_mono fun p hp ↦ ?_).trans (measure_union_le _ _)
    have hp' : ε < dist (Φ (X k p)) (Z k p) := hp
    have h0 : ¬ ε < 0 := not_lt.2 hε.le
    simp only [Prod.dist_eq (x := Φ (X k p)), Prod.dist_eq (x := (Φ (X k p)).2),
      Prod.dist_eq (x := (Φ (X k p)).2.2), Prod.dist_eq (x := (Φ (X k p)).2.2.2),
      lt_max_iff] at hp'
    simp only [Φ, Z, X, PathLaw.lllaw_map, dist_self, h0, false_or] at hp'
    exact hp'.imp (fun h ↦ h.trans_eq (dist_comm _ _)) fun h ↦ h.trans_eq (dist_comm _ _)
  have hZlim := Laws.lljoint_tendsto_of_dist (μ := μ)
    (fun k ↦ hΦc.measurable.comp_aemeasurable (hXm k)) hZm
    (ν := ν.map Φ) (fun h ↦ by
      have := hmap h
      rwa [lintegral_map h.continuous.measurable.coe_nnreal_ennreal hΦc.measurable]) hclose f
  -- back to `𝔼`, and the limit
  have hfm : Measurable fun x ↦ (f x : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
  have hlimit : ∫⁻ x, f x ∂(ν.map Φ) = ∫⁻ ω₀, ∫⁻ w,
      f (F ω₀, Real.exp (-lam) • ((F ω₀).transpose * F ω₀), W w,
        windowOf 0 t₀ 1 (fun t ↦ vecDot (matVecMul (F ω₀) ξ) (w t)),
        windowOf 0 t₀ 1 (fun t ↦ 2 * (t : ℝ) * vecNormSq (matVecMul (F ω₀) ξ))) ∂BW ∂P₀ := by
    have hfΦ : Measurable fun x ↦ (f (Φ x) : ℝ≥0∞) := hfm.comp hΦc.measurable
    rw [lintegral_map hfm hΦc.measurable, hν, lintegral_map' hfΦ.aemeasurable hψm,
      lintegral_prod (fun q ↦ (f (Φ (ψ q)) : ℝ≥0∞)) (hfΦ.comp_aemeasurable hψm)]
    refine lintegral_congr fun ω₀ ↦ lintegral_congr fun w ↦ ?_
    exact congrArg (fun x ↦ (f x : ℝ≥0∞)) (PathLaw.lllaw_map_window ξ t₀ _ _ w)
  rw [← hlimit]
  refine hZlim.congr fun k ↦ ?_
  have hE := PathLaw.llpath2_lagExpect_grad (M (k + N₀)) (hM _) hc hd (hγ _) (m (k + N₀)) ξ hξ
    (hG _) (hGae _) fun ω w D ↦ (f (B (k + N₀) ω w, Y (k + N₀) ω w, Xt (k + N₀) w,
      Mt (k + N₀) ω w, windowOf 0 t₀ (τ (k + N₀)) fun t ↦
        ((3 : ℝ) ^ (-n (k + N₀))) ^ 2 * (D t).toReal) : ℝ≥0∞)
  simp only [LagrangianIntermittency.PathLaw.llpath2_scale_sq] at hE
  refine (PathLaw.llpath1_lagExpect_eq (M (k + N₀)) (hM _) hc hd (hγ _) (m (k + N₀))
    (G := fun ω w ↦ (f (Z k (ω, w)) : ℝ≥0∞)) (hfm.comp_aemeasurable (hZm k))).symm.trans
    (Eq.trans ?_ hE.symm)
  simp only [Z, BY, Mp, Ap, PathLaw.llpath2_A,
    LagrangianIntermittency.PathLaw.llpath2_scale_sq]

end

end LagrangianIntermittency.Provider
