module

public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.startAverage
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.ConditionalProbability
public import LagrangianIntermittency.Paths.Measurable.Kernel
import AnomalousScaling.Model.Core.Facts

/-! # The joint law of (shells, slope, start, path) (`sections/04:102`, `01-statements.tex:247`)

`ljwing_law` is the probability measure `((P ⊗ π) ⊗ unif(□_{m−2})) ⊗ 𝖯^x_ω` on
`(((ℤ → ShellField d) × Vec d) × Vec d) × C([0,∞); ℝ^d)`, the kernel composition of the shells and the
slope, the uniform start in `□_{m−2}` and the cutoff diffusion (a Markov kernel by
`Paths.measurable_cutoffDiffusion`). `ljwing_lintegral_law` says that the integral of an observable of
`((ω, ξ), w)` is the `P ⊗ π`-integral of its `startAverage`: the statements' `Pr N`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization AnomalousScaling SpontaneousStochasticity
  MarkovProcess Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace LagrangianIntermittency.PathWings

noncomputable section

variable {d : ℕ}

/-- The kernel `((ω, ξ), x) ↦ 𝖯^x_ω`. -/
@[expose] def ljwing_kernel (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m : ℤ) :
    Kernel (((ℤ → ShellField d) × Vec d) × Vec d) (ContinuousPath (Vec d)) :=
  ⟨fun a ↦ (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m a.1.1 a.2).toMeasure,
    (Paths.measurable_cutoffDiffusion M hM hc hd hγ ⟨M.nu, M.nu_pos⟩ m).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)⟩

instance ljwing_kernel_isMarkovKernel (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m : ℤ) :
    IsMarkovKernel (ljwing_kernel M hM hc hd hγ m) :=
  ⟨fun a ↦ (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m a.1.1 a.2).2⟩

/-- The joint law of `(ω, ξ, x, w)`: `ω ∼ P`, `ξ ∼ π`, `x` uniform in `□_{m−2}`, `w ∼ 𝖯^x_ω`. -/
@[expose] def ljwing_law (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (π : Measure (Vec d)) (m : ℤ) :
    Measure ((((ℤ → ShellField d) × Vec d) × Vec d) × ContinuousPath (Vec d)) :=
  ((M.P.toMeasure.prod π).prod (ProbabilityTheory.cond volume (cube 0 (m - 2)))).compProd
    (ljwing_kernel M hM hc hd hγ m)

instance ljwing_law_isProbabilityMeasure (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (π : Measure (Vec d))
    [IsProbabilityMeasure π] (m : ℤ) : IsProbabilityMeasure (ljwing_law M hM hc hd hγ π m) := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond volume (cube (0 : Vec d) (m - 2))) :=
    cond_isProbabilityMeasure_of_finite (volume_cube_pos _ _).ne' (volume_cube_lt_top _ _).ne
  unfold ljwing_law
  infer_instance

/-- The integral of an observable `Φ((ω, ξ), w)` under the joint law is the `P ⊗ π`-integral of its
`startAverage` over `□_{m−2}`. -/
theorem ljwing_lintegral_law (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (π : Measure (Vec d))
    [IsProbabilityMeasure π] (m : ℤ)
    {Φ : ((ℤ → ShellField d) × Vec d) × ContinuousPath (Vec d) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ y, Φ (y.1.1, y.2) ∂ljwing_law M hM hc hd hγ π m =
      ∫⁻ q, startAverage (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m q.1) (cube 0 (m - 2))
        (fun w ↦ Φ (q, w)) ∂(M.P.toMeasure.prod π) := by
  have hm : Measurable fun y : (((ℤ → ShellField d) × Vec d) × Vec d) × ContinuousPath (Vec d) ↦
      Φ (y.1.1, y.2) := hΦ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hcond : ∀ g : Vec d → ℝ≥0∞, ∫⁻ x, g x ∂ProbabilityTheory.cond volume (cube (0 : Vec d) (m - 2)) =
      (volume (cube (0 : Vec d) (m - 2)))⁻¹ * ∫⁻ x in cube 0 (m - 2), g x := fun g ↦ by
    rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
  unfold ljwing_law
  rw [Measure.lintegral_compProd hm, lintegral_prod _ ?_]
  · refine lintegral_congr fun q ↦ ?_
    rw [hcond]
    rfl
  · exact (hm.lintegral_kernel_prod_right' (κ := ljwing_kernel M hM hc hd hγ m)).aemeasurable

end

end LagrangianIntermittency.PathWings
