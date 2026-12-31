module

public import SpontaneousStochasticity.Omit.SignedExpansion
public import SpontaneousStochasticity.Omit.SignedOrientation
public import SpontaneousStochasticity.Omit.AffineGradient
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
public import SpontaneousStochasticity.Dirmean.LocalPairing
public import SpontaneousStochasticity.Resolvent.Killed.Variational
import Algsuperdiff.Section5.Support.FieldSolutionMap

/-! # Common-event representatives of the signed expansion -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff Homogenization MeasureTheory Grad Blocks Diffstat Interfaces.Energy
open Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support Interfaces.Compare Interfaces.Blocksetup

/-- The stationary correction for either sign has the oriented
stationary equation. -/
theorem omission_signed_correction_spec {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hk : IsStationarySkewField P κ ρ) (ν : {v : ℝ // 0 < v}) (e : Vec d) (adjoint : Bool) :
    IsShellStationaryGradient P (fun ω => comparisonOrient adjoint (ν.1 • (1 : Mat d) + κ ω 0)) e
      (stationaryCorrection hP (omission_signed_stationary_skew hk adjoint) ν e) := by
  simpa only [omission_orientation_eq adjoint ν _ (hk.2.2.1 _ _)] using
    stationaryCorrection_spec hP (omission_signed_stationary_skew hk adjoint) ν e

/-- On one event, every compatible larger-window representative has
a two-scale expansion on the inner cube. The bases on the larger
window are available for the moving-average argument. -/
theorem ae_omission_signed_expansion_realization {d : ℕ} [NeZero d] {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hγ : 0 < γ) (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (m h h₀ b : ℤ) (h0 : 0 ≤ h₀) (hwidth : h₀ ≤ h) {ρ : ℝ}
    (hk : IsStationarySkewField P
      (fun ω x => retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ ω x) ρ) (e : Vec d) (adjoint : Bool) :
    let U := openCube (0 : Vec d) ((3 : ℝ) ^ (b + 1))
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ b)
    let hQo := (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ b)).isOpen
    let hQU : Q ⊆ U := Dirmean.dirichlet_openCube_mono 0 (show b ≤ b + 1 by omega)
    let s : ℝ := if adjoint then -1 else 1
    let Fn := stationaryCorrection hP (omission_signed_stationary_skew hk adjoint) ν e
    let Fᵢ := fun i : Fin d => stationaryCorrection hP (omission_signed_stationary_skew
      (retainedShellSum_cutoff_isStationarySkewField hP m) adjoint) ν (basisVec i)
    ∀ᵐ ω ∂P.toMeasure, ∀ (u : H1Function U) (p : Vec d),
      isBlockPotentialOn e Fn ω u → ContinuousOn u.toFun (closure Q) →
      let uQ := u.restrict hQo hQU
      let H := fun x => s • finiteShellIncrement ω (m + h₀) (m + h) x
      let F := fun x => (u.toFun x - volumeAverage Q u.toFun) • blockColumnDivergence H x
      let A := fun x => ν.1 • (1 : Mat d) + s • retainedShellSum m ∅ ∅ ω x
      ∃ (ui : Fin d → H1Function U) (w : H10Function Q) (η : H1Function Q),
        (∀ i, isBlockPotentialOn (basisVec i) (Fᵢ i) ω (ui i)) ∧
        let aff := ∑ i, p i • (ui i).restrict hQo hQU
        ContinuousOn F (closure Q) ∧ IsDivFormWeakSolutionOn A Q aff 0 ∧
        IsDivFormWeakSolutionOn A Q uQ F ∧ IsZeroTraceDirichletRhsWeakSolution A Q w (-F) ∧
        IsDivFormWeakSolutionOn A Q η 0 ∧ IsDivFormWeakSolutionOn A Q (η + w.toH1Function) F ∧
        η + w.toH1Function = uQ - aff := by
  intro U Q hQo hQU s Fn Fᵢ
  let hb := retainedShellSum_cutoff_isStationarySkewField hP m
  have hn := ae_omission_signed_potential hP hk ν e adjoint Fn (omission_signed_correction_spec hP hk ν e adjoint)
  have hbᵢ := ae_all_iff.2 fun i : Fin d =>
    ae_omission_signed_potential hP hb ν (basisVec i) adjoint (Fᵢ i)
      (omission_signed_correction_spec hP hb ν (basisVec i) adjoint)
  have hΩ : ∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d γ := by
    exact (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).2 (Model.omegaReg_measure_eq_one P hP)
  filter_upwards [hn, hbᵢ, hΩ] with ω hnω hbω hω
  intro u p hu huC uQ H F A
  choose ui hui using fun i => (hbω i 0 (b + 1)).1
  let uiQ := fun i => (ui i).restrict hQo hQU
  let An := fun x => ν.1 • (1 : Mat d) + s • retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ ω x
  have hμ := ae_mono (Measure.restrict_mono hQU (le_rfl : (volume : Measure (Vec d)) ≤ volume))
  have hun : IsDivFormWeakSolutionOn An Q uQ 0 := by
    have H := (hnω 0 b).2 uQ (hu.filter_mono hμ)
    simpa only [omission_orientation_eq adjoint ν _ (retainedShellSum_skew _ _ _ ω _)] using H
  have huiQ (i : Fin d) : IsDivFormWeakSolutionOn A Q (uiQ i) 0 := by
    have H := (hbω i 0 b).2 (uiQ i) ((hui i).filter_mono hμ)
    simpa only [omission_orientation_eq adjoint ν _ (retainedShellSum_skew _ _ _ ω _)] using H
  obtain ⟨hF, _, ha, huF, w, η, hw, hη, hwη, he⟩ :=
    omission_signed_shell_expansion hγ ⟨ω, hω⟩ ν m h h₀ b h0 hwidth adjoint uQ p uiQ hun huiQ huC
  refine ⟨ui, w, η, hui, hF, ha, huF, hw, hη, hwη, ?_⟩
  change _ = uQ - ∑ i, p i • uiQ i
  rw [he]
  abel

end SpontaneousStochasticity.Omit
