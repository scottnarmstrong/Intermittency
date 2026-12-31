module

public import SpontaneousStochasticity.Omit.CenteredResponse
public import SpontaneousStochasticity.Grad.SkewCoefficientLaw
public import SpontaneousStochasticity.Blocks.SignedAgreement
import Algsuperdiff.Section3.Provider.Multiscale.JCarrierRescale
import Homogenization.Internal.Ch02.Adapters
import SpontaneousStochasticity.Blocks.FieldSymmetry
import Algsuperdiff.Section3.Provider.Stream.LargeCubeLinfty
import Homogenization.CoarseGraining.Translation

/-! # The physical-box response of the centered neutral coefficient -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Section24 Algsuperdiff.Section3
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section3.Provider.BadEvents
open Algsuperdiff.Section3.Provider.Stream
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence
open Homogenization Homogenization.Book Homogenization.Book.Ch02 MeasureTheory
open Blocks Grad

private theorem omission_sub_center_skew {d : ℕ} (j : ShellSequence d) (m h h₀ : ℤ)
    (z x : Vec d) :
    (retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ j x -
        finiteShellIncrement j (m + h₀) (m + h) z).transpose =
      -(retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ j x -
        finiteShellIncrement j (m + h₀) (m + h) z) := by
  rw [Matrix.transpose_sub, retainedShellSum_skew, finiteShellIncrement_skew]
  abel

/-- The neutral skew minus the value of its upper increment at the
specified center, sections/05-contraction.tex:199. -/
@[expose] noncomputable def omissionCenteredSkew {d : ℕ} (m h h₀ : ℤ)
    (j : ShellSequence d) (z : Vec d) : C(Vec d, Mat d) :=
  retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ j -
    ContinuousMap.const (Vec d) (finiteShellIncrement j (m + h₀) (m + h) z)

private noncomputable def omission_centered_family {d : ℕ} (nu : {v : ℝ // 0 < v})
    (m h h₀ : ℤ) (j : ShellSequence d) (z : Vec d) : TriadicCoeffFamily d :=
  Ch04.triadicCoeffFamilyOfAELocallyUniformlyEllipticField
    (skewRegCoeff nu.1 (omissionCenteredSkew m h h₀ j z))
    (skewRegCoeff_locallyUniformlyElliptic nu.1 nu.2 _ (omission_sub_center_skew j m h h₀ z))

/-- The Chapter 2 coefficient on the physical box, recentered at its own
base point. -/
noncomputable def omissionCenteredCoeffOn {d : ℕ} (nu : {v : ℝ // 0 < v})
    (m h h₀ : ℤ) (j : ShellSequence d) (Q : Homogenization.TriadicCube d) :
    CoeffOn (cubeDomain Q) :=
  (omission_centered_family nu m h h₀ j (cubeBasePoint Q)).coeffOn Q

private theorem omission_centered_family_apply {d : ℕ} (nu : {v : ℝ // 0 < v})
    (m h h₀ : ℤ) (j : ShellSequence d) (z : Vec d) (Q : Homogenization.TriadicCube d) (x : Vec d) :
    ((omission_centered_family nu m h h₀ j z).coeffOn Q).toCoeffField x =
      nu.1 • (1 : Mat d) + omissionCenteredSkew m h h₀ j z x := by
  simp only [omission_centered_family, Ch04.triadicCoeffFamilyOfAELocallyUniformlyEllipticField,
    Ch04.coeffOnOfAEEllipticOn_toCoeffField]
  rfl

/-- On the regular event, the physical coefficient is the cutoff plus the
finite upper band recentered at the box center, with the original viscosity. -/
theorem omissionCenteredCoeffOn_apply {d : ℕ} {gamma : ℝ} (hg : 0 < gamma)
    (nu : {v : ℝ // 0 < v}) (m h h₀ : ℤ) (hh₀ : 0 ≤ h₀) (hh : h₀ ≤ h)
    (j : OmegaReg d gamma) (Q : Homogenization.TriadicCube d) (x : Vec d) :
    (omissionCenteredCoeffOn nu m h h₀ j.1 Q).toCoeffField x =
      (coefficientCutoff nu.1 m (Gauge.cutoffSampleOfOmegaReg hg j)) x +
        (finiteShellIncrement j.1 (m + h₀) (m + h) x -
          finiteShellIncrement j.1 (m + h₀) (m + h) (cubeBasePoint Q)) := by
  rw [omissionCenteredCoeffOn, omission_centered_family_apply]
  change nu.1 • (1 : Mat d) + (retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ j.1 x -
    finiteShellIncrement j.1 (m + h₀) (m + h) (cubeBasePoint Q)) = _
  rw [← add_sub_assoc, ← neutralBlockCoefficient_eq_retained hg nu.1 m h h₀ hh₀ hh]
  rw [neutralBlockCoefficient, add_sub_assoc]

/-- Pull the physical-box response of the centered coefficient back to the
unit cube, with the same pair of loadings. -/
theorem omission_centered_response_pullback {d : ℕ} {gamma : ℝ} (hg : 0 < gamma)
    (M : ABKModel d) (m h h₀ : ℤ) (hh₀ : 0 ≤ h₀) (hh : h₀ ≤ h)
    (j : OmegaReg d gamma) (Q : Homogenization.TriadicCube d) (p q : Vec d) :
    let ω := Gauge.cutoffSampleOfOmegaReg hg j
    let a := unitRescaledCutoffCoeff M Q m ω
    let f := shellIncrement ω.1 (m + h₀) (m + h)
    let K := f (cubeBasePoint Q)
    let k := cubeUnitCube Q (subConstShell K (f.skew _) f)
    responseJ (cubeDomain Q) (omissionCenteredCoeffOn ⟨M.nu, M.nu_pos⟩ m h h₀ j.1 Q) p q =
      responseJ (cubeDomain (originCube d 0))
        (perturbCoeffOn (cubeDomain (originCube d 0)) a k.toLInfSkewMatrixFieldOn 1) p q := by
  intro ω a f K k
  let nu : {v : ℝ // 0 < v} := ⟨M.nu, M.nu_pos⟩
  let z := triadicCubeShift Q
  let jt := ShellField.translateSequence z j.1
  let F := omission_centered_family nu m h h₀ jt 0
  have hz : cubeBasePoint Q = z := rfl
  have htr (x : Vec d) :
      ((F.coeffOn (originCube d Q.scale)).toCoeffField) x =
        (omissionCenteredCoeffOn nu m h h₀ j.1 Q).toCoeffField (x + z) := by
    rw [omissionCenteredCoeffOn, omission_centered_family_apply, omission_centered_family_apply]
    change nu.1 • (1 : Mat d) +
        (retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ jt x -
          finiteShellIncrement jt (m + h₀) (m + h) 0) =
      nu.1 • (1 : Mat d) +
        (retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ j.1 (x + z) -
          finiteShellIncrement j.1 (m + h₀) (m + h) (cubeBasePoint Q))
    dsimp only [jt]
    have hinc := finiteShellIncrement_translateShellSeq z j.1 (m + h₀) (m + h) (0 : Vec d)
    change finiteShellIncrement (ShellField.translateSequence z j.1) (m + h₀) (m + h) 0 =
      finiteShellIncrement j.1 (m + h₀) (m + h) (0 + z) at hinc
    rw [retainedShellSum_translate, hinc, zero_add, hz]
  have hresponse : responseJ (cubeDomain Q) (omissionCenteredCoeffOn nu m h h₀ j.1 Q) p q =
      responseJ (cubeDomain (originCube d Q.scale)) (F.coeffOn (originCube d Q.scale)) p q := by
    rw [Internal.Ch02.book_responseJ_eq_ResponseJ, Internal.Ch02.book_responseJ_eq_ResponseJ]
    change ResponseJ (openCubeSet Q) p q _ = ResponseJ (openCubeSet (originCube d Q.scale)) p q _
    rw [openCubeSet_eq_translateSet_originCube_of_triadicCube, ResponseJ_translateSet_eq_translateCoeffField]
    exact congrArg (ResponseJ (openCubeSet (originCube d Q.scale)) p q) (funext fun x => (htr x).symm)
  rw [hresponse, ← Provider.Multiscale.responseJ_originCube_dilate]
  apply responseJ_eq_ofAEEq
  have hdil := (TriadicCoeffFamily.isDilation_dilate (-Q.scale) F (originCube d Q.scale)).coeff_ae_eq
  rw [dilateCube_neg_originCube Q.scale] at hdil
  filter_upwards [hdil, unitRescaledCutoffCoeff_toCoeffField_ae_eq M Q m ω] with y hy ha
  have hy' : undilateVec (-Q.scale) y = ((3 : ℝ) ^ Q.scale) • y := by
    simp [undilateVec, triadicDilationFactor]
  rw [hy, dilateCoeffField, hy', htr, omissionCenteredCoeffOn_apply hg nu m h h₀ hh₀ hh]
  rw [Algsuperdiff.Section24.Sensitivity.Provider.Multiscale.perturbCoeffOn_toCoeffField, one_smul]
  change a.toCoeffField y = _ at ha
  rw [ha]
  change _ = _ + (cubeUnitCube Q (subConstShell K (f.skew _) f)).toLInfSkewMatrixFieldOn.1.1 y
  rw [cubeUnitCube_value, subConstShell_apply]
  have hf (x : Vec d) : f x = finiteShellIncrement j.1 (m + h₀) (m + h) x := by
    rw [show f x = shellIncrement ω.1 (m + h₀) (m + h) x from rfl,
      shellIncrement_apply_eq_cutoff_sub ω (by omega),
      cutoff_sub_cutoff_eq_finiteShellIncrement ω (by omega)]
    rfl
  rw [hf, show K = f (cubeBasePoint Q) from rfl, hf, hz]

end SpontaneousStochasticity.Omit
