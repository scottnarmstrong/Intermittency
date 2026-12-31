module

public import SpontaneousStochasticity.Holderlocal.IndexBounds
public import SpontaneousStochasticity.CoarseObservables.Model
public import Algsuperdiff.Section3.Cutoff.CoefficientFamily
import Algsuperdiff.Section3.Cutoff.Symmetry
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Public

/-! # The translated local index and the global cutoff index -/

public section

namespace SpontaneousStochasticity.Holderlocal

open Homogenization (Vec TriadicCube originCube openCubeSet volumeMeasureOn
  translateSet translateCube descendantTranslationShift)
open Homogenization.Book.Ch02 MeasureTheory CoarseObservables
open Algsuperdiff.Section3

variable {d : ℕ} [NeZero d] {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem holderlocal_coeffOn_eq_cutoff (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m : ℤ) (z : Vec d) (ω : Cutoff.CutoffSample d)
    (R : TriadicCube d) (hR : openCubeSet R ⊆ openCubeSet (originCube d (m + 2))) :
    CoeffOn.AEEq ((holderlocalCoeffFamily nu m z ω.1).coeffOn R)
      ((Cutoff.coefficientCutoffTriadicCoeffFamily (cutoffABKModel P hP nu) m
        (Cutoff.translateCutoffSample z ω)).coeffOn R) := by
  let U := openCube z ((3 : ℝ) ^ (m + 2))
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.1
    (CutoffRegularity.localDepth_isCompact_closure (m + 2) z)
  let M := cutoffABKModel P hP nu
  have ha := holderlocalCoeffFamily_ae_eq nu m z ω.1 R hR
  change _ =ᵐ[volumeMeasureOn (openCubeSet R)] _
  refine ha.trans ?_
  have hb := Cutoff.coefficientCutoffTriadicCoeffFamily_coeffOn_aeeq M m
    (Cutoff.translateCutoffSample z ω) R
  filter_upwards [hb, ae_restrict_mem (Homogenization.measurableSet_openCubeSet R)] with x he hx
  have hxU : x + z ∈ U := by
    change x + z ∈ openCube z ((3 : ℝ) ^ (m + 2))
    rw [ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube]
    exact ⟨x, hR hx, rfl⟩
  rw [he, localCutoffCoeff, dite_eq_left (subset_closure hxU),
    localCutoff_eq_abk_cutoff U m ω, Cutoff.coefficientCutoffCoeffOn_toCoeffField,
    Cutoff.coefficientCutoff_translateCutoffSample]
  change _ = (Cutoff.coefficientCutoff M.nu m ω).toFun (x + z)
  rw [Cutoff.coefficientCutoff_apply]
  rfl

/-- On the full cutoff carrier, the local index of any subcube of the window
is the index of the actual cutoff field at the translated sample. -/
theorem holderlocal_lambdaSq_eq_cutoff (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m : ℤ) (z : Vec d) (ω : Cutoff.CutoffSample d)
    (W : TriadicCube d) (hW : openCubeSet W ⊆ openCubeSet (originCube d (m + 2)))
    (s : ℝ) (q : MultiscaleExponent) :
    lambdaSq W s q (holderlocalCoeffFamily nu m z ω.1) =
      lambdaSq W s q (Cutoff.coefficientCutoffTriadicCoeffFamily (cutoffABKModel P hP nu) m
        (Cutoff.translateCutoffSample z ω)) := by
  let a := holderlocalCoeffFamily nu m z ω.1
  let b := Cutoff.coefficientCutoffTriadicCoeffFamily (cutoffABKModel P hP nu) m
    (Cutoff.translateCutoffSample z ω)
  have hz (R : TriadicCube d) : translateCube (0 : Fin d → ℤ) R = R := by
    cases R
    simp [translateCube]
  have hzs (n : ℕ) : descendantTranslationShift n (0 : Fin d → ℤ) = 0 := by
    ext i
    simp [descendantTranslationShift]
  conv_lhs => rw [← hz W]
  refine lambdaSq_translateCube_of_coarseSigmaStarInvMatrixNorm a b 0 W s q ?_
  intro n R hR
  rw [hzs, hz]
  have hsub := Homogenization.openCubeSet_subset_of_mem_descendantsAtScale
    (sub_le_self W.scale (Int.natCast_nonneg n)) hR
  unfold coarseSigmaStarInvMatrixNorm
  rw [sigmaStarInvCoarse_eq_ofAEEq (holderlocal_coeffOn_eq_cutoff hP nu m z ω R (hsub.trans hW))]

end SpontaneousStochasticity.Holderlocal
