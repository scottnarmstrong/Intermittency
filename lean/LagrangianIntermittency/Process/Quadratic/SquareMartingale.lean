module

public import AnomalousScaling.Frozen.Defs.solutionGrad
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.pathDissipation
public import LagrangianIntermittency.Frozen.Defs.pathIncrement
public import Mathlib.Probability.Martingale.Basic
import IntermittentField.Inviscid.Cell.Cover
import LagrangianIntermittency.Frozen.cutoffDiffusion_spec
import LagrangianIntermittency.Paths.Measurable.Path
import LagrangianIntermittency.Paths.Measurable.Solution
import LagrangianIntermittency.Process.Dirichlet.Martingale
import LagrangianIntermittency.Process.Duality.Occupation
import LagrangianIntermittency.Process.Martingale.Basic
import LagrangianIntermittency.Process.Martingale.Energy
import LagrangianIntermittency.Process.Quadratic.Dissipation
import SpontaneousStochasticity.Viscous.Stopped.RestartIntegral

/-!
# `𝖬² − A` is a martingale (Step 4 of Proposition 4.4(d), 07:57)

For `u = u_m[ξ]`, `T = T(□_m)` and `ω ∈ Ω_♮`: for almost every `x ∈ □_m`, `𝔼^x[A_t] < ∞`, the
process `u²(X_{t∧T}) − A_t`, hence `𝖬² − A`, is a martingale under `𝖯^x_ω`, and
`𝔼^x[𝖬_t²] = 𝔼^x[A_t]`. The Markov property at rational times uses the energy identity of Step 3 at
the present position; real times follow by right limits.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess SpontaneousStochasticity
  AnomalousScaling DivergenceFormProcess.Form Set Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Topology

namespace LagrangianIntermittency.Process

variable {d : ℕ}

/-- **The restart identity** behind Step 4: if the energy identity at time `h` holds at every point
of `U \ N`, and the path does not sit in `N` at time `s` before the exit from `U`, then `Z =
u²(X_{·∧T}) − A` has the same integral at the times `s` and `s + h` over every `ℱ_s`-measurable set
of paths. -/
private theorem ljmartB_setIntegral_restart {L : Vec d → PathLaw d}
    {K : SubMarkovKernelSemigroup (Vec d)} (hM : IsStrongMarkovPathFamily L K)
    {U : Set (Vec d)} (hU : IsOpen U) (ν : ℝ) {g : Vec d → Vec d} (hg : Measurable g)
    {u : Vec d → ℝ} (hu : Measurable u) (x : Vec d) (s h : ℝ≥0) {N : Set (Vec d)}
    (hdyn : ∀ y ∈ U, y ∉ N →
      (∫⁻ p, pathDissipation U ν g h p ∂(L y).toMeasure) < ⊤ ∧
      Integrable (fun p ↦ u (p (stoppedTime U h p)) ^ 2) (L y).toMeasure ∧
      (∫ p, u (p (stoppedTime U h p)) ^ 2 ∂(L y).toMeasure) - u y ^ 2 =
        (∫⁻ p, pathDissipation U ν g h p ∂(L y).toMeasure).toReal)
    (hN : ∀ᵐ p ∂(L x).toMeasure, (s : ℝ≥0∞) < ContinuousPath.exitTime U p → p s ∉ N)
    (hsq : ∀ t, Integrable (fun p ↦ u (p (stoppedTime U t p)) ^ 2) (L x).toMeasure)
    (hA : (∫⁻ p, pathDissipation U ν g (s + h) p ∂(L x).toMeasure) < ⊤)
    {B : Set (ContinuousPath (Vec d))}
    (hB : MeasurableSet[ContinuousPath.canonicalFiltration (alpha := Vec d) s] B) :
    ∫ p in B, (u (p (stoppedTime U (s + h) p)) ^ 2 -
        (pathDissipation U ν g (s + h) p).toReal) ∂(L x).toMeasure =
      ∫ p in B, (u (p (stoppedTime U s p)) ^ 2 -
        (pathDissipation U ν g s p).toReal) ∂(L x).toMeasure := by
  set μ := (L x).toMeasure with hμ
  obtain ⟨had, hmono, -⟩ := ljmartB_adapted_A hU ν hg
  have hAm (t : ℝ≥0) : Measurable (pathDissipation U ν g t) :=
    (had t).mono (ContinuousPath.canonicalFiltration.le t) le_rfl
  have hsh : (∫⁻ p, pathDissipation U ν g s p ∂μ) ≠ ⊤ :=
    ((lintegral_mono fun p ↦ hmono p le_self_add).trans_lt hA).ne
  have hAi (t : ℝ≥0) (ht : t ≤ s + h) :
      Integrable (fun p ↦ (pathDissipation U ν g t p).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top (hAm t).aemeasurable
      ((lintegral_mono fun p ↦ hmono p ht).trans_lt hA).ne
  have hZi (t : ℝ≥0) (ht : t ≤ s + h) : Integrable (fun p ↦ u (p (stoppedTime U t p)) ^ 2 -
      (pathDissipation U ν g t p).toReal) μ := (hsq t).sub (hAi t ht)
  set S := {p : ContinuousPath (Vec d) | (s : ℝ≥0∞) < ContinuousPath.exitTime U p} with hSdef
  have hS : MeasurableSet[ContinuousPath.canonicalFiltration (alpha := Vec d) s] S :=
    ContinuousPath.measurableSet_lt_exitTime_canonicalFiltration U hU s
  have hS' := ContinuousPath.canonicalFiltration.le s S hS
  rw [← integral_inter_add_sdiff hS' (hZi (s + h) le_rfl).integrableOn,
    ← integral_inter_add_sdiff hS' (hZi s le_self_add).integrableOn]
  congr 1
  swap
  · -- the path has left `U` before the time `s`
    refine setIntegral_congr_fun ((ContinuousPath.canonicalFiltration.le s B hB).diff hS')
      fun p hp ↦ ?_
    have hT : ContinuousPath.exitTime U p ≤ (s : ℝ≥0∞) := not_lt.mp hp.2
    have hτ : stoppedTime U (s + h) p = stoppedTime U s p := by
      unfold stoppedTime
      rw [min_eq_right hT, min_eq_right (hT.trans (ENNReal.coe_le_coe.mpr le_self_add))]
    have hAeq : pathDissipation U ν g (s + h) p = pathDissipation U ν g s p := by
      unfold pathDissipation
      rw [hτ]
    simp only [hτ, hAeq]
  -- the Markov property at the time `s`
  have hBS : MeasurableSet (B ∩ S) := (ContinuousPath.canonicalFiltration.le s B hB).inter hS'
  let κ : Kernel (ContinuousPath (Vec d)) (ContinuousPath (Vec d)) :=
    ⟨fun p ↦ (L (p s)).toMeasure, measurable_subtype_coe.comp
      (hM.1.comp (ContinuousPath.measurable_coordinateProcess s))⟩
  have hmap : (μ.restrict (B ∩ S)).map (ContinuousPath.shift s) = κ ∘ₘ (μ.restrict (B ∩ S)) := by
    have e := hM.2.2.2.2 x (fun _ ↦ (s : WithTop ℝ≥0)) (isStoppingTime_const _ _) (B ∩ S) (by
      rw [IsStoppingTime.measurableSpace_const]
      exact hB.inter hS)
    rw [Measure.comp_eq_comp_const_apply, Kernel.comp_apply, Kernel.const_apply]
    simpa only [WithTop.coe_lt_top, ofPred_true, inter_univ, WithTop.untopD_coe,
      show (⇑κ) = fun p ↦ (L (p s)).toMeasure from rfl] using e
  have hmk (F : ContinuousPath (Vec d) → ℝ≥0∞) (hF : Measurable F) :
      ∫⁻ p in B ∩ S, F (ContinuousPath.shift s p) ∂μ =
        ∫⁻ p in B ∩ S, ∫⁻ w, F w ∂(L (p s)).toMeasure ∂μ := by
    rw [← lintegral_map hF (ContinuousPath.measurable_shift_fixed s), hmap,
      Measure.lintegral_bind κ.aemeasurable hF.aemeasurable]
    rfl
  have hsqm (t : ℝ≥0) : Measurable fun p : ContinuousPath (Vec d) ↦
      ENNReal.ofReal (u (p (stoppedTime U t p)) ^ 2) :=
    ((hu.comp (Paths.measurable_eval_stoppedTime hU t)).pow_const 2).ennreal_ofReal
  have hum : Measurable fun p : ContinuousPath (Vec d) ↦ ENNReal.ofReal (u (p s) ^ 2) :=
    ((hu.comp (ContinuousPath.measurable_coordinateProcess s)).pow_const 2).ennreal_ofReal
  have hgood : ∀ᵐ p ∂μ.restrict (B ∩ S), p s ∈ U ∧ p s ∉ N := by
    filter_upwards [ae_restrict_mem hBS, ae_restrict_of_ae hN] with p hp hpN
    exact ⟨ContinuousPath.mem_of_lt_exitTime U p s hp.2, hpN hp.2⟩
  have hpath : ∀ᵐ p ∂μ.restrict (B ∩ S),
      stoppedTime U s p = s ∧
      ENNReal.ofReal (u (p (stoppedTime U (s + h) p)) ^ 2) =
        ENNReal.ofReal (u (ContinuousPath.shift s p
          (stoppedTime U h (ContinuousPath.shift s p))) ^ 2) ∧
      pathDissipation U ν g (s + h) p =
        pathDissipation U ν g s p + pathDissipation U ν g h (ContinuousPath.shift s p) := by
    filter_upwards [ae_restrict_mem hBS] with p hp
    obtain ⟨hτ, hadd⟩ := ljmartB_pathDissipation_add ν hg s h p hp.2
    refine ⟨?_, ?_, hadd⟩
    · unfold stoppedTime
      rw [min_eq_left (le_of_lt hp.2), ENNReal.toNNReal_coe]
    · rw [hτ, ContinuousPath.shift_apply]
  -- the energy identity at the present position
  have henergy : ∀ᵐ p ∂μ.restrict (B ∩ S),
      ∫⁻ w, ENNReal.ofReal (u (w (stoppedTime U h w)) ^ 2) ∂(L (p s)).toMeasure =
        ENNReal.ofReal (u (p s) ^ 2) +
          ∫⁻ w, pathDissipation U ν g h w ∂(L (p s)).toMeasure := by
    filter_upwards [hgood] with p hp
    obtain ⟨hfin, hint, heq⟩ := hdyn (p s) hp.1 hp.2
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _),
      sub_eq_iff_eq_add'.1 heq, ENNReal.ofReal_add (sq_nonneg _) ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hfin.ne]
  have key : (∫⁻ p in B ∩ S, ENNReal.ofReal (u (p (stoppedTime U (s + h) p)) ^ 2) ∂μ) +
        ∫⁻ p in B ∩ S, pathDissipation U ν g s p ∂μ =
      (∫⁻ p in B ∩ S, ENNReal.ofReal (u (p s) ^ 2) ∂μ) +
        ∫⁻ p in B ∩ S, pathDissipation U ν g (s + h) p ∂μ := by
    have h1 : (∫⁻ p in B ∩ S, ENNReal.ofReal (u (p (stoppedTime U (s + h) p)) ^ 2) ∂μ) =
        (∫⁻ p in B ∩ S, ENNReal.ofReal (u (p s) ^ 2) ∂μ) +
          ∫⁻ p in B ∩ S, pathDissipation U ν g h (ContinuousPath.shift s p) ∂μ := by
      rw [lintegral_congr_ae (hpath.mono fun p hp ↦ hp.2.1), hmk _ (hsqm h),
        lintegral_congr_ae henergy, lintegral_add_left hum, hmk _ (hAm h)]
    have h2 : (∫⁻ p in B ∩ S, pathDissipation U ν g (s + h) p ∂μ) =
        (∫⁻ p in B ∩ S, pathDissipation U ν g s p ∂μ) +
          ∫⁻ p in B ∩ S, pathDissipation U ν g h (ContinuousPath.shift s p) ∂μ := by
      rw [lintegral_congr_ae (hpath.mono fun p hp ↦ hp.2.2), lintegral_add_left (hAm s)]
    rw [h1, h2]
    ring
  -- back to Bochner integrals
  have hsqR (t : ℝ≥0) : ∫ p in B ∩ S, u (p (stoppedTime U t p)) ^ 2 ∂μ =
      (∫⁻ p in B ∩ S, ENNReal.ofReal (u (p (stoppedTime U t p)) ^ 2) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      (hsq t).aestronglyMeasurable.restrict
  have hAR (t : ℝ≥0) (ht : t ≤ s + h) :
      ∫ p in B ∩ S, (pathDissipation U ν g t p).toReal ∂μ =
        (∫⁻ p in B ∩ S, pathDissipation U ν g t p ∂μ).toReal :=
    integral_toReal (hAm t).aemeasurable (ae_restrict_of_ae (ae_lt_top (hAm t)
      ((lintegral_mono fun p ↦ hmono p ht).trans_lt hA).ne))
  have hfinA (t : ℝ≥0) (ht : t ≤ s + h) :
      (∫⁻ p in B ∩ S, pathDissipation U ν g t p ∂μ) ≠ ⊤ :=
    ((setLIntegral_le_lintegral _ _).trans_lt
      ((lintegral_mono fun p ↦ hmono p ht).trans_lt hA)).ne
  have hfin1 : (∫⁻ p in B ∩ S, ENNReal.ofReal (u (p (stoppedTime U (s + h) p)) ^ 2) ∂μ) ≠ ⊤ :=
    ((setLIntegral_le_lintegral _ _).trans_lt (hsq (s + h)).lintegral_lt_top).ne
  have hU0 : (∫⁻ p in B ∩ S, ENNReal.ofReal (u (p s) ^ 2) ∂μ) =
      ∫⁻ p in B ∩ S, ENNReal.ofReal (u (p (stoppedTime U s p)) ^ 2) ∂μ :=
    lintegral_congr_ae (hpath.mono fun p hp ↦ by simp only [hp.1])
  have hfin0 : (∫⁻ p in B ∩ S, ENNReal.ofReal (u (p (stoppedTime U s p)) ^ 2) ∂μ) ≠ ⊤ :=
    ((setLIntegral_le_lintegral _ _).trans_lt (hsq s).lintegral_lt_top).ne
  rw [hU0] at key
  have keyR := congrArg ENNReal.toReal key
  rw [ENNReal.toReal_add hfin1 (hfinA s le_self_add),
    ENNReal.toReal_add hfin0 (hfinA (s + h) le_rfl),
    ← hsqR, ← hsqR, ← hAR s le_self_add, ← hAR (s + h) le_rfl] at keyR
  rw [integral_sub (hsq (s + h)).integrableOn (hAi (s + h) le_rfl).integrableOn,
    integral_sub (hsq s).integrableOn (hAi s le_self_add).integrableOn]
  linarith

/-- **Proposition 4.4(d), clause (iii)** (without the moment bound): for almost every `x ∈ □_m`,
`𝔼^x_ω[A_t] < ∞` for every `t`, `𝖬² − A` is a martingale under `𝖯^x_ω`, and
`𝔼^x_ω[𝖬_t²] = 𝔼^x_ω[A_t]`. -/
theorem ljmartB_square_martingale (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (M : ABKModel d) (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) (ξ : Vec d) :
    haveI : NeZero d := ⟨by omega⟩
    let L : Vec d → PathLaw d := cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω
    let U : Set (Vec d) := cube 0 m
    let u : Vec d → ℝ := continuousSolution M m ξ ω
    let g : Vec d → Vec d := solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0
    let Mp : ℝ≥0 → ContinuousPath (Vec d) → ℝ := fun t p ↦ pathIncrement U u t p
    let A : ℝ≥0 → ContinuousPath (Vec d) → ℝ≥0∞ := fun t p ↦ pathDissipation U M.nu g t p
    ∀ᵐ x ∂volume.restrict U,
      (∀ t, ∫⁻ p, A t p ∂(L x).toMeasure < ⊤) ∧
      Martingale (fun t p ↦ Mp t p ^ 2 - (A t p).toReal) ContinuousPath.canonicalFiltration
        (L x).toMeasure ∧
      ∀ t : ℝ≥0, ∫⁻ p, ENNReal.ofReal (Mp t p ^ 2) ∂(L x).toMeasure =
        ∫⁻ p, A t p ∂(L x).toMeasure := by
  have : NeZero d := ⟨by omega⟩
  intro L U u g Mp A
  have hUo : IsOpen U := (cube_isDomain (0 : Vec d) m).1
  have hUm : MeasurableSet U := hUo.measurableSet
  have hQ : U = openCube 0 ((3 : ℝ) ^ m) := IntermittentField.ivcell_cube_eq_openCube 0 m
  have huc : Continuous u := (Paths.isContinuousRep_continuousSolution M m ξ ω).1
  have hgm : Measurable g := measurable_const.add (Lp.stronglyMeasurable _).measurable
  obtain ⟨had, hmono, hcont⟩ := ljmartB_adapted_A hUo M.nu hgm
  have hAm (t : ℝ≥0) : Measurable (A t) :=
    (had t).mono (ContinuousPath.canonicalFiltration.le t) le_rfl
  obtain ⟨_, hM⟩ := ((cutoffDiffusion_spec hd hγ ⟨M.nu, M.nu_pos⟩ m ω).1 hω).1.1
  set B₀ : ℝ := Real.sqrt d / 2 * (3 : ℝ) ^ m * Book.Ch02.vecNorm ξ with hB₀
  -- `u(X_{t∧T})` is bounded for the paths from a point of `U`
  have hbd {y : Vec d} (hy : y ∈ U) : ∀ᵐ p ∂(L y).toMeasure,
      ∀ t : ℝ≥0, |u (p (stoppedTime U t p))| ≤ B₀ := by
    filter_upwards [ljmartA_ae_start hd hγ _ m hω y] with p hp t
    exact ljmartA_abs_continuousSolution_le M m ξ ω
      (ljmartA_stopped_mem_closure (hp.symm ▸ hy) t)
  have hsqB {y : Vec d} (hy : y ∈ U) : ∀ᵐ p ∂(L y).toMeasure,
      ∀ t : ℝ≥0, ‖u (p (stoppedTime U t p)) ^ 2‖ ≤ B₀ ^ 2 := by
    filter_upwards [hbd hy] with p hp t
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hp t) 2
  have hsq {y : Vec d} (hy : y ∈ U) (t : ℝ≥0) :
      Integrable (fun p ↦ u (p (stoppedTime U t p)) ^ 2) (L y).toMeasure :=
    Integrable.of_bound ((huc.measurable.comp
      (Paths.measurable_eval_stoppedTime hUo t)).pow_const 2).aestronglyMeasurable (B₀ ^ 2)
      ((hsqB hy).mono fun p hp ↦ hp t)
  -- the null set where the energy identity fails
  have hener := ljmartA_energy hd hγ M m hω ξ
  obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hener)
  have hNae : ∀ᵐ x ∂volume.restrict U, x ∉ N := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [Measure.restrict_apply hNm]
    exact le_antisymm ((Measure.le_restrict_apply _ _).trans_eq' rfl |>.trans_eq hN0) zero_le
  have hgood {y : Vec d} (hy : y ∉ N) (t : ℚ≥0) :
      (∫⁻ p, A t p ∂(L y).toMeasure) < ⊤ ∧
        (∫ p, u (p (stoppedTime U t p)) ^ 2 ∂(L y).toMeasure) - u y ^ 2 =
          (∫⁻ p, A t p ∂(L y).toMeasure).toReal := by
    by_contra h
    exact hy (hsub fun H ↦ h (H t))
  -- a.e. `x`: almost surely the path avoids `N` at all rational times before the exit
  have hocc : ∀ᵐ x ∂volume.restrict U, ∀ s : ℚ≥0, ∀ᵐ p ∂(L x).toMeasure,
      ((s : ℝ≥0) : ℝ≥0∞) < ContinuousPath.exitTime U p → p (s : ℝ≥0) ∉ N := by
    rw [ae_all_iff]
    intro s
    have h0 : ∀ᵐ x ∂volume.restrict (openCube 0 ((3 : ℝ) ^ m)),
        N.indicator (1 : Vec d → ℝ≥0∞) x = 0 := by
      rw [← hQ]
      exact hNae.mono fun x hx ↦ indicator_of_notMem hx _
    have h := ljdual_null hd hγ M m hω 0 (show (0 : ℝ) < 3 ^ m by positivity)
      (N.indicator 1) (measurable_const.indicator hNm) h0 (s : ℝ≥0)
    simp only [← hQ] at h
    filter_upwards [h] with x hx
    filter_upwards [hx] with p hp hT hmem
    have h1 := hp.1
    rw [indicator_of_mem (show p ∈ {p : ContinuousPath (Vec d) |
      ((s : ℝ≥0) : ℝ≥0∞) < ContinuousPath.exitTime U p} from hT), indicator_of_mem hmem] at h1
    exact one_ne_zero h1
  filter_upwards [hocc, hNae, ae_restrict_mem hUm] with x hxN hx0 hx
  set μ := (L x).toMeasure with hμ
  -- finiteness at all times
  have hfin (t : ℝ≥0) : (∫⁻ p, A t p ∂μ) < ⊤ := by
    obtain ⟨n, hn⟩ := exists_nat_ge t
    refine (lintegral_mono fun p ↦ hmono p (hn.trans_eq (by simp : (n : ℝ≥0) =
      ((n : ℚ≥0) : ℝ≥0)))).trans_lt (hgood hx0 n).1
  have hAi (t : ℝ≥0) : Integrable (fun p ↦ (A t p).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top (hAm t).aemeasurable (hfin t).ne
  set Z : ℝ≥0 → ContinuousPath (Vec d) → ℝ := fun t p ↦
    u (p (stoppedTime U t p)) ^ 2 - (A t p).toReal with hZ
  have hZi (t : ℝ≥0) : Integrable (Z t) μ := (hsq hx t).sub (hAi t)
  have hZad : StronglyAdapted ContinuousPath.canonicalFiltration Z := fun t ↦ by
    have h1 := ljdir_stronglyAdapted hUo (V := fun y ↦ u y ^ 2) (F := fun _ ↦ 0)
      (huc.measurable.pow_const 2) measurable_const t
    simp only [integral_zero, add_zero] at h1
    exact h1.sub (had t).ennreal_toReal.stronglyMeasurable
  -- rational times
  have hrat (a b : ℚ≥0) (hab : a ≤ b) (C : Set (ContinuousPath (Vec d)))
      (hC : MeasurableSet[ContinuousPath.canonicalFiltration (alpha := Vec d) (a : ℝ≥0)] C) :
      ∫ p in C, Z b p ∂μ = ∫ p in C, Z a p ∂μ := by
    have hb : (b : ℝ≥0) = (a : ℝ≥0) + ((b - a : ℚ≥0) : ℝ≥0) := by
      rw [← NNRat.cast_add, add_tsub_cancel_of_le hab]
    rw [hb]
    refine ljmartB_setIntegral_restart hM hUo M.nu hgm huc.measurable x a ((b - a : ℚ≥0) : ℝ≥0)
      (N := N) (fun y hy hyN ↦ ?_) (hxN a) (hsq hx) (hfin _) hC
    exact ⟨(hgood hyN (b - a)).1, hsq hy _, (hgood hyN (b - a)).2⟩
  -- continuity of `Z` in time
  have hZcont : ∀ᵐ p ∂μ, Continuous fun t ↦ Z t p := by
    have hall : ∀ᵐ p ∂μ, ∀ n : ℕ, A n p < ⊤ :=
      ae_all_iff.2 fun n ↦ ae_lt_top (hAm n) (hfin n).ne
    filter_upwards [hall] with p hp
    have hp' (t : ℝ≥0) : A t p < ⊤ := by
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact (hmono p hn).trans_lt (hp n)
    have hT : Continuous fun s : ℝ≥0 ↦ stoppedTime U s p :=
      ENNReal.continuousOn_toNNReal.comp_continuous
        (ENNReal.continuous_coe.min continuous_const)
        fun s ↦ ((min_le_left _ _).trans_lt ENNReal.coe_lt_top).ne
    exact ((huc.comp ((map_continuous p).comp hT)).pow 2).sub
      (ENNReal.continuousOn_toReal.comp_continuous (hcont p hp') fun t ↦ (hp' t).ne)
  have hZmart : Martingale Z ContinuousPath.canonicalFiltration μ := by
    refine ⟨hZad, fun s t hst ↦ (ae_eq_condExp_of_forall_setIntegral_eq
      (ContinuousPath.canonicalFiltration.le s) (hZi t) (fun C _ _ ↦ (hZi s).integrableOn)
      (fun C hC _ ↦ ?_) (hZad s).aestronglyMeasurable).symm⟩
    -- dyadic right approximations of the two times
    set r : ℝ≥0 → ℕ → ℚ≥0 := fun v k ↦ (⌈(v : ℝ) * 2 ^ k⌉₊ : ℚ≥0) / 2 ^ k with hr
    have hcast (v : ℝ≥0) (k : ℕ) :
        ((r v k : ℝ≥0) : ℝ) = (⌈(v : ℝ) * 2 ^ k⌉₊ : ℝ) / 2 ^ k := by
      simp only [hr, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_pow, NNRat.cast_ofNat,
        NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
    have hle (v : ℝ≥0) (k : ℕ) : v ≤ r v k := by
      rw [← NNReal.coe_le_coe, hcast, le_div_iff₀ (by positivity)]
      exact Nat.le_ceil _
    have hlim (v : ℝ≥0) : Tendsto (fun k ↦ (r v k : ℝ≥0)) atTop (𝓝 v) := by
      rw [← NNReal.tendsto_coe]
      simp only [hcast]
      exact (tendsto_nat_ceil_mul_div_atTop v.coe_nonneg).comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have hup (v : ℝ≥0) (k : ℕ) : (r v k : ℝ≥0) ≤ (⌈(v : ℝ)⌉₊ : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, hcast, NNReal.coe_natCast, div_le_iff₀ (by positivity)]
      have h : ⌈(v : ℝ) * 2 ^ k⌉₊ ≤ ⌈(v : ℝ)⌉₊ * 2 ^ k := by
        refine Nat.ceil_le.2 ?_
        push_cast
        gcongr
        exact Nat.le_ceil _
      exact_mod_cast h
    have hconv (v : ℝ≥0) : Tendsto (fun k ↦ ∫ p in C, Z (r v k) p ∂μ) atTop
        (𝓝 (∫ p in C, Z v p ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun p ↦ B₀ ^ 2 + (A (⌈(v : ℝ)⌉₊ : ℝ≥0) p).toReal)
        (fun k ↦ (hZi _).aestronglyMeasurable.restrict)
        ((integrable_const (B₀ ^ 2)).add (hAi _)).restrict (fun k ↦ ?_) ?_
      · refine ae_restrict_of_ae ?_
        filter_upwards [hsqB hx, ae_lt_top (hAm (⌈(v : ℝ)⌉₊ : ℝ≥0)) (hfin _).ne] with p hp hpA
        refine (norm_sub_le _ _).trans (add_le_add (hp _) ?_)
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_mono hpA.ne (hmono p (hup v k))
      · refine ae_restrict_of_ae ?_
        filter_upwards [hZcont] with p hp
        exact (hp.tendsto v).comp (hlim v)
    have heq (k : ℕ) : ∫ p in C, Z (r t k) p ∂μ = ∫ p in C, Z (r s k) p ∂μ := by
      refine hrat _ _ ?_ C (ContinuousPath.canonicalFiltration.mono (hle s k) C hC)
      simp only [hr]
      gcongr
    exact tendsto_nhds_unique (hconv s) ((hconv t).congr heq)
  -- `𝖬² − A = Z − 2u(x)𝖬 − u(x)²`
  have hMp : Martingale Mp ContinuousPath.canonicalFiltration μ :=
    ljmartA_martingale hd hγ M m hω ξ hx
  set Y : ℝ≥0 → ContinuousPath (Vec d) → ℝ := fun t p ↦ Mp t p ^ 2 - (A t p).toReal with hY
  have hYad : StronglyAdapted ContinuousPath.canonicalFiltration Y := fun t ↦
    ((hMp.stronglyAdapted t).pow 2).sub (had t).ennreal_toReal.stronglyMeasurable
  have hYmart : Martingale Y ContinuousPath.canonicalFiltration μ := by
    set W : ℝ≥0 → ContinuousPath (Vec d) → ℝ :=
      Z - (2 * u x) • Mp - fun (_ : ℝ≥0) (_ : ContinuousPath (Vec d)) ↦ u x ^ 2 with hWdef
    have hW : Martingale W ContinuousPath.canonicalFiltration μ :=
      (hZmart.sub (hMp.smul (2 * u x))).sub (martingale_const _ _ _)
    have hae (t : ℝ≥0) : Y t =ᵐ[μ] W t := by
      filter_upwards [ljmartA_ae_start hd hγ _ m hω x] with p hp
      change Mp t p ^ 2 - (A t p).toReal =
        u (p (stoppedTime U t p)) ^ 2 - (A t p).toReal - 2 * u x * Mp t p - u x ^ 2
      simp only [Mp, pathIncrement, hp]
      ring
    exact ⟨hYad, fun s t hst ↦ (condExp_congr_ae (hae t)).trans
      ((hW.condExp_ae_eq hst).trans (hae s).symm)⟩
  refine ⟨hfin, hYmart, fun t ↦ ?_⟩
  have hY0 (p : ContinuousPath (Vec d)) : Y 0 p = 0 := by
    have hτ : stoppedTime U 0 p = 0 := by simp [stoppedTime]
    have hA0 : A 0 p = 0 := by simp [A, pathDissipation, hτ]
    simp only [hY, Mp, pathIncrement, hτ, hA0, sub_self, ENNReal.toReal_zero]
    ring
  have hMi : Integrable (fun p ↦ Mp t p ^ 2) μ := by
    refine Integrable.of_bound ((hMp.stronglyAdapted t).pow 2
      |>.mono (ContinuousPath.canonicalFiltration.le t)).aestronglyMeasurable ((2 * B₀) ^ 2) ?_
    filter_upwards [hbd hx] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
    have h0 : stoppedTime U 0 p = 0 := by simp [stoppedTime]
    rw [two_mul]
    exact add_le_add (hp t) (h0 ▸ hp 0)
  have hint : ∫ p, Y t p ∂μ = 0 := by
    have h := hYmart.setIntegral_eq (zero_le : 0 ≤ t) MeasurableSet.univ
    simp only [setIntegral_univ, hY0, integral_zero] at h
    exact h.symm
  rw [integral_sub hMi (hAi t), sub_eq_zero] at hint
  rw [← ofReal_integral_eq_lintegral_ofReal hMi (ae_of_all _ fun _ ↦ sq_nonneg _), hint,
    integral_toReal (hAm t).aemeasurable (ae_lt_top (hAm t) (hfin t).ne),
    ENNReal.ofReal_toReal (hfin t).ne]

end LagrangianIntermittency.Process
