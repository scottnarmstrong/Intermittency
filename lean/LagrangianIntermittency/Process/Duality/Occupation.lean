module

public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.stoppedTime
import LagrangianIntermittency.Process.Duality.Axis
import LagrangianIntermittency.Process.Negate.Sample
import LagrangianIntermittency.Frozen.cutoffDiffusion_spec
import SpontaneousStochasticity.Resolvent.Killed.Variational
import SpontaneousStochasticity.Tight.DiscountedExit
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # Occupation duality and subinvariance of Lebesgue measure for the killed cutoff diffusion

`sections/07-diffusion.tex:35–43`: the identity `e.diff.occupation`, obtained by integrating the
duality in time, the two inequalities `e.diff.subinvariance`, and their consequence for data which
vanish almost everywhere in the cube. All statements hold for every `ω ∈ Ω_♮`, hence also for `−ω`
(`ljnegs_mem_omegaReg`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Process

variable {d : ℕ}

private theorem ljdual_measurable_alive {U : Set (Vec d)} (hU : IsOpen U) {φ : Vec d → ℝ≥0∞}
    (hφ : Measurable φ) :
    Measurable fun z : ℝ × ContinuousPath (Vec d) ↦
      {p : ContinuousPath (Vec d) | (z.1.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U p}.indicator
        (fun p ↦ φ (p z.1.toNNReal)) z.2 := by
  have hs : MeasurableSet {z : ℝ × ContinuousPath (Vec d) |
      (z.1.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U z.2} :=
    measurableSet_lt
      (measurable_coe_nnreal_ennreal.comp (measurable_real_toNNReal.comp measurable_fst))
      ((ContinuousPath.measurable_exitTime U hU).comp measurable_snd)
  have hf : Measurable fun z : ℝ × ContinuousPath (Vec d) ↦ φ (z.2 z.1.toNNReal) :=
    hφ.comp (ContinuousEval.continuous_eval.measurable.comp
      (measurable_snd.prodMk (measurable_real_toNNReal.comp measurable_fst)))
  exact hf.indicator hs

/-- The time integral up to `s ∧ T(U)` is the integral over `[0, s)` of the observable killed at
`T(U)`. -/
private theorem ljdual_setLIntegral_stoppedTime (U : Set (Vec d))
    (φ : Vec d → ℝ≥0∞) (s : ℝ≥0) (p : ContinuousPath (Vec d)) :
    ∫⁻ τ in Set.Ico (0 : ℝ) (stoppedTime U s p), φ (p τ.toNNReal) =
      ∫⁻ τ in Set.Ico (0 : ℝ) s,
        {q : ContinuousPath (Vec d) | (τ.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U q}.indicator
          (fun q ↦ φ (q τ.toNNReal)) p := by
  set A : Set ℝ := {τ | (τ.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U p} with hA
  have hAm : MeasurableSet A :=
    measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_real_toNNReal)
      measurable_const
  have hlt (q : ℝ≥0) : q < stoppedTime U s p ↔
      q < s ∧ (q : ℝ≥0∞) < ContinuousPath.exitTime U p := by
    unfold stoppedTime
    rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal
      (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)), lt_min_iff, ENNReal.coe_lt_coe]
  have hset : Set.Ico (0 : ℝ) (stoppedTime U s p) = A ∩ Set.Ico (0 : ℝ) s := by
    ext τ
    by_cases hτ : 0 ≤ τ
    · simp only [Set.mem_Ico, Set.mem_inter_iff, hτ, true_and, ← Real.toNNReal_lt_iff_lt_coe hτ,
        hlt, hA, Set.mem_ofPred_eq]
      exact and_comm
    · simp [hτ]
  rw [hset, ← setLIntegral_indicator hAm]
  refine lintegral_congr fun τ ↦ ?_
  by_cases hτ : τ ∈ A
  · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem (show p ∈ {q : ContinuousPath (Vec d) |
      (τ.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U q} from hτ)]
  · rw [Set.indicator_of_notMem hτ, Set.indicator_of_notMem (show p ∉ {q : ContinuousPath (Vec d) |
      (τ.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U q} from hτ)]

/-- Tonelli: a paired occupation time is the time integral of the paired killed expectations. -/
private theorem ljdual_lintegral_occupation {U : Set (Vec d)} (hU : IsOpen U)
    {L : Vec d → PathLaw d} (hL : Measurable fun x ↦ (L x).toMeasure) (μ : Measure (Vec d))
    [SFinite μ] {φ ψ : Vec d → ℝ≥0∞} (hφ : Measurable φ) (hψ : Measurable ψ) (s : ℝ≥0) :
    ∫⁻ x, ψ x * ∫⁻ p, (∫⁻ τ in Set.Ico (0 : ℝ) (stoppedTime U s p), φ (p τ.toNNReal))
        ∂(L x).toMeasure ∂μ =
      ∫⁻ τ in Set.Ico (0 : ℝ) s, ∫⁻ x, ψ x * ∫⁻ p,
        {q : ContinuousPath (Vec d) | (τ.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U q}.indicator
          (fun q ↦ φ (q τ.toNNReal)) p ∂(L x).toMeasure ∂μ := by
  let κ : Kernel (Vec d) (ContinuousPath (Vec d)) := ⟨fun x ↦ (L x).toMeasure, hL⟩
  have : IsMarkovKernel κ := ⟨fun x ↦ (L x).2⟩
  have hG := ljdual_measurable_alive hU hφ
  have hm : Measurable fun z : Vec d × ℝ ↦ ∫⁻ p,
      {q : ContinuousPath (Vec d) | (z.2.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U q}.indicator
        (fun q ↦ φ (q z.2.toNNReal)) p ∂(L z.1).toMeasure :=
    (hG.comp ((measurable_snd.comp measurable_fst).prodMk
      measurable_snd)).lintegral_kernel_prod_right' (κ := κ.comap Prod.fst measurable_fst)
  rw [lintegral_lintegral_swap (f := fun (τ : ℝ) (x : Vec d) ↦ ψ x * ∫⁻ p,
    {q : ContinuousPath (Vec d) | (τ.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U q}.indicator
      (fun q ↦ φ (q τ.toNNReal)) p ∂(L x).toMeasure)
    (((hψ.comp measurable_fst).mul hm).comp measurable_swap).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [lintegral_const_mul (ψ x) (f := fun τ : ℝ ↦ ∫⁻ p,
    {q : ContinuousPath (Vec d) | (τ.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U q}.indicator
      (fun q ↦ φ (q τ.toNNReal)) p ∂(L x).toMeasure) (hm.comp measurable_prodMk_left)]
  simp only [ljdual_setLIntegral_stoppedTime]
  exact congrArg (ψ x * ·) (lintegral_lintegral_swap
    (f := fun (p : ContinuousPath (Vec d)) (τ : ℝ) ↦
      {q : ContinuousPath (Vec d) | (τ.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U q}.indicator
        (fun q ↦ φ (q τ.toNNReal)) p)
    (hG.comp measurable_swap).aemeasurable)

/-- On `Ω_♮` the laws `𝖯^x_ω` depend measurably on the starting point. -/
private theorem ljdual_measurable_law (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) :
    Measurable fun x ↦ (cutoffDiffusion hd hγ ν m ω x).toMeasure := by
  obtain ⟨K, hK⟩ := ((cutoffDiffusion_spec hd hγ ν m ω).1 hω).1.1
  exact measurable_subtype_coe.comp hK.1

/-- **Occupation duality** (`e.diff.occupation`): for `ω ∈ Ω_♮`, an axis-parallel cube `U`,
nonnegative Borel `φ, ψ` and `s ≥ 0`,
`∫_U ψ(x) 𝔼^x_ω[∫_0^{s∧T(U)} φ(X_r) dr] dx = ∫_U φ(x) 𝔼^x_{−ω}[∫_0^{s∧T(U)} ψ(X_r) dr] dx`. -/
theorem ljdual_occupation (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d)
    (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (φ ψ : Vec d → ℝ≥0∞) (hφ : Measurable φ) (hψ : Measurable ψ) (s : ℝ≥0) :
    let U : Set (Vec d) := openCube z r
    ∫⁻ x in U, ψ x * ∫⁻ p, (∫⁻ τ in Set.Ico (0 : ℝ) (stoppedTime U s p), φ (p τ.toNNReal))
        ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure =
      ∫⁻ x in U, φ x * ∫⁻ p, (∫⁻ τ in Set.Ico (0 : ℝ) (stoppedTime U s p), ψ (p τ.toNNReal))
        ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m (ShellField.negateSequence ω) x).toMeasure := by
  intro U
  have hU : IsOpen U := (Resolvent.killed_openCube_domain z r).isOpen
  rw [ljdual_lintegral_occupation hU (ljdual_measurable_law hd hγ _ m hω) _ hφ hψ,
    ljdual_lintegral_occupation hU
      (ljdual_measurable_law hd hγ _ m (ljnegs_mem_omegaReg hω)) _ hψ hφ]
  exact lintegral_congr fun τ ↦ ljdual_axis hd hγ M m hω z hr φ ψ hφ hψ τ.toNNReal

/-- **Subinvariance of Lebesgue measure** for the killed diffusion (`e.diff.subinvariance`): for
`ω ∈ Ω_♮`, an axis-parallel cube `U`, nonnegative Borel `φ` and `t ≥ 0`,
`∫_U 𝔼^x_ω[φ(X_t) 1_{t<T(U)}] dx ≤ ∫_U φ` and `∫_U 𝔼^x_ω[∫_0^{t∧T(U)} φ(X_r) dr] dx ≤ t ∫_U φ`.
The same holds for `−ω` (apply at `ljnegs_mem_omegaReg hω`). -/
theorem ljdual_subinvariance (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d)
    (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (φ : Vec d → ℝ≥0∞) (hφ : Measurable φ) (t : ℝ≥0) :
    let U : Set (Vec d) := openCube z r
    let L := cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω
    (∫⁻ x in U, ∫⁻ p,
        {p : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime U p}.indicator
          (fun p ↦ φ (p t)) p ∂(L x).toMeasure) ≤ ∫⁻ x in U, φ x ∧
      (∫⁻ x in U, ∫⁻ p, (∫⁻ τ in Set.Ico (0 : ℝ) (stoppedTime U t p), φ (p τ.toNNReal))
        ∂(L x).toMeasure) ≤ t * ∫⁻ x in U, φ x := by
  intro U L
  constructor
  · have h := ljdual_axis hd hγ M m hω z hr φ (fun _ ↦ 1) hφ measurable_const t
    simp only [one_mul] at h
    refine h.trans_le (lintegral_mono fun x ↦ mul_le_of_le_one_right' ?_)
    refine (lintegral_mono fun p ↦ Set.indicator_le_self _ _ p).trans ?_
    simp
  · have h := ljdual_occupation hd hγ M m hω z hr φ (fun _ ↦ 1) hφ measurable_const t
    simp only [one_mul] at h
    refine h.trans_le ?_
    rw [← lintegral_const_mul (t : ℝ≥0∞) hφ]
    refine lintegral_mono fun x ↦ ?_
    rw [mul_comm (t : ℝ≥0∞)]
    refine mul_le_mul_right ?_ (φ x)
    refine (lintegral_mono (g := fun _ ↦ (t : ℝ≥0∞)) fun p ↦ ?_).trans (by simp)
    have hT : stoppedTime U t p ≤ t := by
      unfold stoppedTime
      exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top (min_le_left _ _)).trans (by simp)
    simpa using hT

/-- **Null data** (07:43): if `φ = 0` almost everywhere in the axis-parallel cube `U`, then for
every `t` and almost every `x ∈ U`, `𝖯^x_ω`-almost surely `φ(X_t) 1_{t<T(U)} = 0` and
`∫_0^{T(U)} φ(X_r) dr = 0`. -/
theorem ljdual_null (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d)
    (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (φ : Vec d → ℝ≥0∞) (hφ : Measurable φ)
    (h0 : ∀ᵐ x ∂volume.restrict (openCube z r), φ x = 0) (t : ℝ≥0) :
    let U : Set (Vec d) := openCube z r
    let L := cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω
    ∀ᵐ x ∂volume.restrict U, ∀ᵐ p ∂(L x).toMeasure,
      {p : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime U p}.indicator
          (fun p ↦ φ (p t)) p = 0 ∧
        ∫⁻ τ in {τ : ℝ | 0 ≤ τ ∧ (τ.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U p},
          φ (p τ.toNNReal) = 0 := by
  intro U L
  have hU : IsOpen U := (Resolvent.killed_openCube_domain z r).isOpen
  let κ : Kernel (Vec d) (ContinuousPath (Vec d)) :=
    ⟨fun x ↦ (L x).toMeasure, ljdual_measurable_law hd hγ _ m hω⟩
  have hint : ∫⁻ x in U, φ x = 0 := (lintegral_congr_ae h0).trans lintegral_zero
  have hzero {F : ContinuousPath (Vec d) → ℝ≥0∞} (hF : Measurable F)
      (h : ∫⁻ x in U, ∫⁻ p, F p ∂(L x).toMeasure ≤ 0) :
      ∀ᵐ x ∂volume.restrict U, ∀ᵐ p ∂(L x).toMeasure, F p = 0 := by
    have h1 := (lintegral_eq_zero_iff (hF.lintegral_kernel (κ := κ))).1 (nonpos_iff_eq_zero.1 h)
    filter_upwards [h1] with x hx
    exact (lintegral_eq_zero_iff hF).1 hx
  have hfix : ∀ᵐ x ∂volume.restrict U, ∀ᵐ p ∂(L x).toMeasure,
      {p : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime U p}.indicator
        (fun p ↦ φ (p t)) p = 0 :=
    hzero ((hφ.comp (ContinuousPath.continuous_eval (alpha := Vec d) t).measurable).indicator
        (measurableSet_lt measurable_const (ContinuousPath.measurable_exitTime U hU)))
      ((ljdual_subinvariance hd hγ M m hω z hr φ hφ t).1.trans_eq hint)
  have hocc : ∀ᵐ x ∂volume.restrict U, ∀ᵐ p ∂(L x).toMeasure, ∀ n : ℕ,
      ∫⁻ τ in Set.Ico (0 : ℝ) (stoppedTime U n p), φ (p τ.toNNReal) = 0 := by
    simp only [ae_all_iff]
    intro n
    refine hzero ?_
      ((ljdual_subinvariance hd hγ M m hω z hr φ hφ n).2.trans_eq (by rw [hint, mul_zero]))
    simp only [ljdual_setLIntegral_stoppedTime]
    exact (ljdual_measurable_alive hU hφ).lintegral_prod_left'
      (μ := volume.restrict (Set.Ico (0 : ℝ) ((n : ℝ≥0) : ℝ)))
  filter_upwards [hfix, hocc] with x hx hx'
  filter_upwards [hx, hx'] with p hp hp'
  refine ⟨hp, nonpos_iff_eq_zero.1 ?_⟩
  have hsub : {τ : ℝ | 0 ≤ τ ∧ (τ.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U p} ⊆
      ⋃ n : ℕ, Set.Ico (0 : ℝ) (stoppedTime U n p) := by
    rintro τ ⟨hτ, hτT⟩
    obtain ⟨n, hn⟩ := exists_nat_gt τ
    refine Set.mem_iUnion.2 ⟨n, hτ, (Real.toNNReal_lt_iff_lt_coe hτ).1 ?_⟩
    rw [← ENNReal.coe_lt_coe]
    unfold stoppedTime
    rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))]
    refine lt_min (ENNReal.coe_lt_coe.2 ?_) hτT
    exact (Real.toNNReal_lt_iff_lt_coe hτ).2 (by simpa using hn)
  refine (lintegral_mono_set hsub).trans ((lintegral_iUnion_le _ _).trans_eq ?_)
  simp only [hp', tsum_zero]

end LagrangianIntermittency.Process
