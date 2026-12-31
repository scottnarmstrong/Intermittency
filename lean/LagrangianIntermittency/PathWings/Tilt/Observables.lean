module

public import LagrangianIntermittency.PathWings.Tilt.Law
public import LagrangianIntermittency.Frozen.Defs.pathIncrement
public import LagrangianIntermittency.Frozen.Defs.pathMaxIncrement
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import LagrangianIntermittency.Paths.Measurable.Path
import LagrangianIntermittency.Paths.Measurable.Solution
import LagrangianIntermittency.Paths.Measurable.Observables

/-! # The increment and the maximal increment as observables on `((ω, ξ), w)` (`sections/04:98-113`)

`ljwing_obsInc` is `Z = 3^{-n}|𝖬_{τ_n}|` and `ljwing_obsMax` is `Z = 3^{-n}𝖬*_{τ_n}`, both `ℝ≥0∞`-valued
and Borel in `((ω, ξ), w)`. `ljwing_tail_eq` and `ljwing_moment_eq` read the tail `ℙ[Z ≥ e]` and the
moments `𝔼 Z^t` under the joint law as `P ⊗ π`-integrals of `startAverage`s, the quantities of the
statements. -/

public section

open MeasureTheory ProbabilityTheory Homogenization AnomalousScaling SpontaneousStochasticity
  MarkovProcess Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathWings

noncomputable section

variable {d : ℕ}

/-- `Z = 3^{-n}|𝖬_{τ_n}|`. -/
@[expose] def ljwing_obsInc (M : ABKModel d) (m n : ℤ)
    (z : ((ℤ → ShellField d) × Vec d) × ContinuousPath (Vec d)) : ℝ≥0∞ :=
  ENNReal.ofReal ((3 : ℝ) ^ (-n) * |pathIncrement (cube 0 m) (continuousSolution M m z.1.2 z.1.1)
    (diffusiveTime M n).toNNReal z.2|)

/-- `Z = 3^{-n}𝖬*_{τ_n}`. -/
@[expose] def ljwing_obsMax (M : ABKModel d) (m n : ℤ)
    (z : ((ℤ → ShellField d) × Vec d) × ContinuousPath (Vec d)) : ℝ≥0∞ :=
  ENNReal.ofReal ((3 : ℝ) ^ (-n)) * pathMaxIncrement (cube 0 m)
    (continuousSolution M m z.1.2 z.1.1) (diffusiveTime M n).toNNReal z.2

/-- The tail `ℙ[Z ≥ e]` under the joint law is the `P ⊗ π`-integral of the `startAverage` of the
indicator of `{Z ≥ e}`, for a Borel observable. -/
theorem ljwing_tail_eq (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (π : Measure (Vec d))
    [IsProbabilityMeasure π] (m : ℤ)
    {Obs : ((ℤ → ShellField d) × Vec d) × ContinuousPath (Vec d) → ℝ≥0∞} (hO : Measurable Obs)
    (e : ℝ) :
    ∫⁻ q, startAverage (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m q.1) (cube 0 (m - 2))
        (fun w ↦ if ENNReal.ofReal e ≤ Obs (q, w) then 1 else 0) ∂(M.P.toMeasure.prod π) =
      ljwing_law M hM hc hd hγ π m {y | ENNReal.ofReal e ≤ Obs (y.1.1, y.2)} := by
  have hS : MeasurableSet {z | ENNReal.ofReal e ≤ Obs z} := measurableSet_le measurable_const hO
  have hΦ : Measurable fun z ↦ if ENNReal.ofReal e ≤ Obs z then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite hS measurable_const measurable_const
  refine (ljwing_lintegral_law M hM hc hd hγ π m hΦ).symm.trans ?_
  have hS' : MeasurableSet {y : (((ℤ → ShellField d) × Vec d) × Vec d) × ContinuousPath (Vec d) |
      ENNReal.ofReal e ≤ Obs (y.1.1, y.2)} :=
    hS.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  rw [← lintegral_indicator_one hS']
  exact lintegral_congr fun y ↦ by simp [Set.indicator]

/-- The moments `𝔼 Z^t` under the joint law, as in `ljwing_tail_eq`. -/
theorem ljwing_moment_eq (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (π : Measure (Vec d))
    [IsProbabilityMeasure π] (m : ℤ)
    {Obs : ((ℤ → ShellField d) × Vec d) × ContinuousPath (Vec d) → ℝ≥0∞} (hO : Measurable Obs)
    (t : ℝ) :
    ∫⁻ y, Obs (y.1.1, y.2) ^ t ∂ljwing_law M hM hc hd hγ π m =
      ∫⁻ q, startAverage (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m q.1) (cube 0 (m - 2))
        (fun w ↦ Obs (q, w) ^ t) ∂(M.P.toMeasure.prod π) :=
  ljwing_lintegral_law M hM hc hd hγ π m (Φ := fun z ↦ Obs z ^ t) (hO.pow_const t)

/-- The integrand `startAverage` of a tail event is Borel in `(ω, ξ)`, for a Borel observable. -/
theorem ljwing_measurable_Z (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m : ℤ)
    {Obs : ((ℤ → ShellField d) × Vec d) × ContinuousPath (Vec d) → ℝ≥0∞} (hO : Measurable Obs)
    (e : ℝ) :
    Measurable fun q : (ℤ → ShellField d) × Vec d ↦
      startAverage (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m q.1) (cube 0 (m - 2))
        (fun w ↦ if ENNReal.ofReal e ≤ Obs (q, w) then 1 else 0) := by
  have hΦ : Measurable fun z : (((ℤ → ShellField d) × Vec d) × Vec d) × ContinuousPath (Vec d) ↦
      if ENNReal.ofReal e ≤ Obs (z.1.1, z.2) then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite (measurableSet_le measurable_const
      (hO.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
      measurable_const measurable_const
  have h := (Paths.measurable_lintegral_observable M hM hc hd hγ ⟨M.nu, M.nu_pos⟩ m
    (Φ := fun z : ((ℤ → ShellField d) × Vec d × Vec d) × ContinuousPath (Vec d) ↦
      if ENNReal.ofReal e ≤ Obs ((z.1.1, z.1.2.1), z.2) then (1 : ℝ≥0∞) else 0)
    (Measurable.ite (measurableSet_le measurable_const (hO.comp
      (((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd)))
      measurable_const measurable_const)).comp Paths.measurable_assoc
  exact Paths.measurable_startAverage (S := cube 0 (m - 2))
    (L := fun q : (ℤ → ShellField d) × Vec d ↦ cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m q.1)
    (G := fun q w ↦ if ENNReal.ofReal e ≤ Obs (q, w) then 1 else 0) h

/-- The integrand of the statements for the increment: `⨍ 𝖯^x_ω[e ≤ 3^{-n}|𝖬_{τ_n}|] dx`. -/
@[expose] def ljwing_Zinc (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d)
    (m n : ℤ) (e : ℝ) (q : (ℤ → ShellField d) × Vec d) : ℝ≥0∞ :=
  startAverage (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m q.1) (cube 0 (m - 2)) fun w ↦
    if e ≤ (3 : ℝ) ^ (-n) * |pathIncrement (cube 0 m) (continuousSolution M m q.2 q.1)
      (diffusiveTime M n).toNNReal w| then 1 else 0

/-- The integrand of the statements for the maximal increment. -/
@[expose] def ljwing_Zmax (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d)
    (m n : ℤ) (e : ℝ) (q : (ℤ → ShellField d) × Vec d) : ℝ≥0∞ :=
  startAverage (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m q.1) (cube 0 (m - 2)) fun w ↦
    if ENNReal.ofReal e ≤ ENNReal.ofReal ((3 : ℝ) ^ (-n)) * pathMaxIncrement (cube 0 m)
      (continuousSolution M m q.2 q.1) (diffusiveTime M n).toNNReal w then 1 else 0

theorem ljwing_Zinc_eq (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d) (m n : ℤ)
    (e : ℝ) (q : (ℤ → ShellField d) × Vec d) :
    ljwing_Zinc hd hγ M m n e q = startAverage (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m q.1)
      (cube 0 (m - 2)) fun w ↦ if ENNReal.ofReal e ≤ ljwing_obsInc M m n (q, w) then 1 else 0 := by
  unfold ljwing_Zinc ljwing_obsInc
  congr 1
  funext w
  have h0 : 0 ≤ (3 : ℝ) ^ (-n) * |pathIncrement (cube 0 m) (continuousSolution M m q.2 q.1)
      (diffusiveTime M n).toNNReal w| := by positivity
  simp only [ENNReal.ofReal_le_ofReal_iff h0]

theorem ljwing_Zmax_eq (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d) (m n : ℤ)
    (e : ℝ) (q : (ℤ → ShellField d) × Vec d) :
    ljwing_Zmax hd hγ M m n e q = startAverage (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m q.1)
      (cube 0 (m - 2)) fun w ↦ if ENNReal.ofReal e ≤ ljwing_obsMax M m n (q, w) then 1 else 0 :=
  rfl

variable [NeZero d] (M : ABKModel d) (m n : ℤ)

private theorem ljwing_measurable_solution :
    Measurable fun z : ((ℤ → ShellField d) × Vec d) × Vec d ↦
      continuousSolution M m z.1.2 z.1.1 z.2 := by
  have hf : Measurable fun z : ((ℤ → ShellField d) × Vec d) × Vec d ↦ (z.1.1, z.1.2, z.2) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  simpa only [Function.comp_def] using (Paths.measurable_continuousSolution M m).comp hf

/-- `ljwing_obsInc` is Borel. -/
theorem ljwing_measurable_obsInc : Measurable (ljwing_obsInc M m n) :=
  ENNReal.measurable_ofReal.comp (measurable_const.mul (continuous_abs.measurable.comp
    (Paths.measurable_pathIncrement (cube_isDomain (0 : Vec d) m).1
      (u := fun q : (ℤ → ShellField d) × Vec d ↦ continuousSolution M m q.2 q.1)
      (ljwing_measurable_solution M m) (diffusiveTime M n).toNNReal)))

/-- `ljwing_obsMax` is Borel. -/
theorem ljwing_measurable_obsMax : Measurable (ljwing_obsMax M m n) :=
  measurable_const.mul (Paths.measurable_pathMaxIncrement (cube_isDomain (0 : Vec d) m).1
    (u := fun q : (ℤ → ShellField d) × Vec d ↦ continuousSolution M m q.2 q.1)
    (ljwing_measurable_solution M m)
    (fun q ↦ (Paths.isContinuousRep_continuousSolution M m q.2 q.1).1)
    (diffusiveTime M n).toNNReal)

end

end LagrangianIntermittency.PathWings
