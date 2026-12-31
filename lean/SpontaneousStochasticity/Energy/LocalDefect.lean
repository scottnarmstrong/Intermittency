module

public import SpontaneousStochasticity.Radial.CutoffData
public import SpontaneousStochasticity.Interfaces.Energygood
public import Homogenization.Book.Ch03.ABK26.LocalCoarseGrainingResponse
import SpontaneousStochasticity.Fixed.DefectMeasurability
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.Blocks.FieldSymmetry
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport

/-! # The good-cell defect in the radial coefficient carrier -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization Homogenization.Book.Ch02 Homogenization.Book.Ch03.ABK26
open MeasureTheory Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Gauge Radial CoarseObservables ZeroTraceNegativeNorm Interfaces

/-- On the cube where the clamped local cutoff agrees with the regular
sample, the defect uses the same responses as the signed radial carrier. -/
theorem block_local_defect_radial {d : ℕ} [NeZero d] {γ cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
    (hγ : 0 < γ) (ω : OmegaReg d γ) (ν : {v : ℝ // 0 < v}) (m k : ℤ)
    (adjoint : Bool)
    (heq : ∀ x ∈ openCube (0 : Vec d) ((3 : ℝ) ^ k),
      (Energygood.blockLocalSkew m ω.1).1 x = Blocks.retainedShellSum m ∅ ∅ ω.1 x) :
    let Q := originCube d k
    let j := if adjoint then negateOmegaReg ω else ω
    let a := coefficientCutoffCoeffOn (cutoffABKModel P hP ν) m
      (cutoffSampleOfOmegaReg hγ (translateOmegaReg 0 j)) Q
    let σ : ℝ := effectiveDiffusivity P hP m ν
    (∀ x, a.toCoeffField x =
      Compare.comparisonOrient adjoint (ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω.1 x)) ∧
    HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
      (rootPointwiseCoeffFamily Q a) (scalarMatrix σ) =
      Energygood.blockLocalDefect ν σ m k adjoint ω.1 := by
  intro Q j a σ
  let κ := Energygood.blockLocalSkew m ω.1
  let b := Blocksetup.blockCenteredCoeffFamily ν 0 κ.1 κ.2 adjoint
  have hs : ∀ x, (Blocks.retainedShellSum m ∅ ∅ ω.1 x).transpose =
      -Blocks.retainedShellSum m ∅ ∅ ω.1 x := Blocks.retainedShellSum_skew m ∅ ∅ ω.1
  have hA (x : Vec d) : a.toCoeffField x =
      Compare.comparisonOrient adjoint (ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω.1 x) := by
    obtain ⟨hp, hn, _, _⟩ := radial_cutoff_coeffs_translate P hP hγ ω ν 0 m k x
    have hcut := Blocks.retainedShellSum_eq_abk_cutoff hγ ω m x
    cases adjoint with
    | false =>
      simpa only [a, j, Q, add_zero, ← hcut, Compare.comparisonOrient, Bool.false_eq_true, ite_false,
        scalarMatrix] using hp
    | true =>
      change _ = (ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω.1 x).transpose
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hs]
      simpa only [a, j, Q, Bool.true_eq, ite_true, add_zero, ← hcut, sub_eq_add_neg, scalarMatrix] using hn
  refine ⟨hA, ?_⟩
  change HomogenizationErrorOnCube Q _ _ _ (rootPointwiseCoeffFamily Q a) _ =
    HomogenizationErrorOnCube Q _ _ _ b _
  have hroot : CoeffOn.AEEq ((rootPointwiseCoeffFamily Q a).coeffOn Q) (b.coeffOn Q) := by
    refine (rootPointwiseCoeffFamily_root_aeeq Q a).trans ?_
    refine ae_restrict_of_forall_mem (measurableSet_openCubeSet Q) fun x hx => ?_
    have hx' : x ∈ openCube (0 : Vec d) ((3 : ℝ) ^ k) := by
      rw [openCube_eq_translateSet_originCube, translateSet_zero]
      exact hx
    have hκ : κ.1 x = Blocks.retainedShellSum m ∅ ∅ ω.1 x := heq x hx'
    rw [hA]
    cases adjoint with
    | false =>
      change ν.1 • (1 : Mat d) + _ = ν.1 • (1 : Mat d) + κ.1 (x + 0)
      rw [add_zero, hκ]
    | true =>
      change (ν.1 • (1 : Mat d) + _).transpose = ν.1 • (1 : Mat d) + (κ.1 (x + 0)).transpose
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, add_zero, hκ]
  apply Fixed.fixed_defect_eq_of_agree_on_root
  intro R hsub
  have he : ((rootPointwiseCoeffFamily Q a).coeffOn Q).toCoeffField
      =ᵐ[volume.restrict (openCubeSet R)] (b.coeffOn Q).toCoeffField :=
    (show _ =ᵐ[volume.restrict (openCubeSet Q)] _ from hroot).filter_mono
      (ae_mono (Measure.restrict_mono_set _ hsub))
  exact ((rootPointwiseCoeffFamily Q a).restrictsTo_of_subset hsub).trans
    (he.trans (b.restrictsTo_of_subset hsub).symm)

end SpontaneousStochasticity.Energy
