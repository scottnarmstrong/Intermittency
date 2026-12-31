module

public import LagrangianIntermittency.PathWings.Tilt.Observables
public import LagrangianIntermittency.Frozen.Defs.pathDissipation
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.solutionGrad
import LagrangianIntermittency.Paths.Measurable.Path
import LagrangianIntermittency.Paths.Measurable.Indep
import LagrangianIntermittency.Paths.Measurable.Observables
import AnomalousScaling.Model.Core.Facts
import SpontaneousStochasticity.Invariance.ViscousMeasure

/-! # The dissipation along the path as an observable (`sections/04:98-113`)

`ljwing_obsDiss G` is `Z = A_{τ_n}/(2τ_nσ̄_m)` for a jointly Borel gradient representative `G`
(`Paths.exists_gradRepresentative`). `Paths.startAverage_comp_pathDissipation_congr` identifies
`ljwing_Zdiss`, the integrand of the statements (with the representative `solutionGrad`), with the
tail of `Z`; it is Borel in `(ω, ξ)`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization AnomalousScaling SpontaneousStochasticity
  MarkovProcess SpontaneousStochasticity.Viscous Algsuperdiff.Frozen.Assumptions
  Algsuperdiff.Section3
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathWings

noncomputable section

variable {d : ℕ}

/-- `Z = A_{τ_n}/(2τ_nσ̄_m)` for a gradient representative `G`. -/
@[expose] def ljwing_obsDiss (M : ABKModel d) (G : (ℤ → ShellField d) → Vec d → Vec d → Vec d)
    (m n : ℤ) (z : ((ℤ → ShellField d) × Vec d) × ContinuousPath (Vec d)) : ℝ≥0∞ :=
  pathDissipation (cube 0 m) M.nu (G z.1.1 z.1.2) (diffusiveTime M n).toNNReal z.2 /
    ENNReal.ofReal (2 * diffusiveTime M n * sigmaBar M m)

/-- `ljwing_obsDiss` is Borel for a jointly Borel `G`. -/
theorem ljwing_measurable_obsDiss (M : ABKModel d)
    {G : (ℤ → ShellField d) → Vec d → Vec d → Vec d}
    (hG : Measurable fun q : (ℤ → ShellField d) × Vec d × Vec d ↦ G q.1 q.2.1 q.2.2) (m n : ℤ) :
    Measurable (ljwing_obsDiss M G m n) :=
  (Paths.measurable_pathDissipation (cube_isDomain (0 : Vec d) m).1 M.nu
    (g := fun q : (ℤ → ShellField d) × Vec d ↦ G q.1 q.2)
    (hG.comp Paths.measurable_assoc) _).div_const _

/-- The integrand of the statements for the dissipation, with the representative `solutionGrad`. -/
@[expose] def ljwing_Zdiss (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d)
    (m n : ℤ) (e : ℝ) (q : (ℤ → ShellField d) × Vec d) : ℝ≥0∞ :=
  haveI : NeZero d := ⟨by omega⟩
  startAverage (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m q.1) (cube 0 (m - 2)) fun w ↦
    if ENNReal.ofReal e ≤ pathDissipation (cube 0 m) M.nu
        (solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m q.1)
          (coeffField_isUniformlyElliptic M.nu_pos m q.1 (cube_isDomain 0 m).2.1) q.2 0)
        (diffusiveTime M n).toNNReal w / ENNReal.ofReal (2 * diffusiveTime M n * sigmaBar M m)
    then 1 else 0

/-- For the representative `G`, the integrand of the statements is the tail of `Z`. -/
theorem ljwing_Zdiss_eq [NeZero d] (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d) (m n : ℤ)
    (e : ℝ) {G : (ℤ → ShellField d) → Vec d → Vec d → Vec d}
    (hae : ∀ ω ξ, G ω ξ =ᵐ[volume.restrict (cube 0 m)]
      solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0)
    (q : (ℤ → ShellField d) × Vec d) :
    ljwing_Zdiss hd hγ M m n e q = startAverage (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m q.1)
      (cube 0 (m - 2)) fun w ↦ if ENNReal.ofReal e ≤ ljwing_obsDiss M G m n (q, w) then 1 else 0 :=
  (Paths.startAverage_comp_pathDissipation_congr hd hγ ⟨M.nu, M.nu_pos⟩ m q.1
    (cube_isDomain (0 : Vec d) m).1 (cube_sub_two_subset 0 m) M.nu (hae q.1 q.2).symm
    (diffusiveTime M n).toNNReal fun A ↦
      if ENNReal.ofReal e ≤ A / ENNReal.ofReal (2 * diffusiveTime M n * sigmaBar M m)
      then 1 else 0)

end

end LagrangianIntermittency.PathWings
