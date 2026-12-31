module

public import SpontaneousStochasticity.LocalBlock.CellTests
public import SpontaneousStochasticity.LocalBlock.CoarseTests
import all SpontaneousStochasticity.LocalBlock.CellTests
import Algsuperdiff.Section4.Provider.Annular.TransposeError
import SpontaneousStochasticity.Radial.CutoffData
import SpontaneousStochasticity.Fixed.DefectMeasurability

/-! # Signed cutoff quantities read from the raw good tests -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization CoarseObservables
open Homogenization.Book.Ch02
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Provider.Annular
open Algsuperdiff.Section3.Provider.Localization

/-- On the regularity carrier the one defect test controls both signed
cutoff families. The defect is invariant under transpose. -/
theorem localBlock_goodDefect_cutoff {d : ℕ} [NeZero d] {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (hγ : 0 < γ) (W : Set (Vec d)) [CompactSpace (closure W)]
    (j : ℤ) (z : Vec d) (hW : openCube z ((3 : ℝ) ^ j) ⊆ W)
    (m : ℤ) (ν : {v : ℝ // 0 < v}) (ω : OmegaReg d γ) (δ : ℝ)
    (h : ω.1 ∈ localBlock_goodDefectSet W j z hW m ν (effectiveDiffusivity P hP m ν) δ)
    (b : Bool) :
    let Q := originCube d j
    let ω' := Gauge.cutoffSampleOfOmegaReg hγ
      (Gauge.translateOmegaReg z (if b then Gauge.negateOmegaReg ω else ω))
    let σ := effectiveDiffusivity P hP m ν
    HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
      (coefficientCutoffTriadicCoeffFamily (cutoffABKModel P hP ν) m ω') (scalarMatrix σ.1) ≤ δ := by
  intro Q ω' σ
  have hD₀ := (localBlock_parentCoarseTests_agree hP hγ W j z hW m false ν ω).1
  let M := cutoffABKModel P hP ν
  let ω₀ := Gauge.cutoffSampleOfOmegaReg hγ (Gauge.translateOmegaReg z ω)
  let a := coefficientCutoffTriadicCoeffFamily M m ω₀
  have hD : HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) a (scalarMatrix σ.1) ≤ δ :=
    hD₀ ▸ h
  cases b
  · exact hD
  · have he : ω' = negateCutoffSample ω₀ := by
      apply Subtype.ext
      funext i
      exact translate_negate z (ω.1 i)
    change HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
      (coefficientCutoffTriadicCoeffFamily M m ω') (scalarMatrix σ.1) ≤ δ
    rw [he, HomogenizationErrorOnCube_eq_ofAEEq
      (coefficientCutoffTriadicCoeffFamily_negateCutoffSample_aeEq M m ω₀)]
    exact (homogenizationErrorOnCube_adjointFamily a Q (1 / 32) .infinity (.finite 2) σ.2).trans_le hD

/-- The good raw ellipticity test controls both signed cutoff families at
the same threshold. The divisions match the Caccioppoli interface. -/
theorem localBlock_goodEllipticity_cutoff {d : ℕ} [NeZero d] {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (hγ : 0 < γ) (W : Set (Vec d)) [CompactSpace (closure W)]
    (j : ℤ) (z : Vec d) (hW : openCube z ((3 : ℝ) ^ j) ⊆ W)
    (m : ℤ) (ν : {v : ℝ // 0 < v}) (ω : OmegaReg d γ) (T : ℝ)
    (h : ω.1 ∈ localBlock_goodEllipticitySet W j z hW m ν (effectiveDiffusivity P hP m ν) T)
    (b : Bool) :
    let Q := originCube d j
    let ω' := Gauge.cutoffSampleOfOmegaReg hγ
      (Gauge.translateOmegaReg z (if b then Gauge.negateOmegaReg ω else ω))
    let a := coefficientCutoffTriadicCoeffFamily (cutoffABKModel P hP ν) m ω'
    let σ := effectiveDiffusivity P hP m ν
    LambdaSq Q (1 / 32) (.finite 1) a / σ.1 ≤ T ∧
      σ.1 / lambdaSq Q (1 / 32) (.finite 1) a ≤ T := by
  intro Q ω' a σ
  have hh := (localBlock_parentCoarseTests_agree hP hγ W j z hW m b ν ω).2
  obtain ⟨hl, hu⟩ := h b
  exact ⟨(by rw [div_eq_mul_inv, mul_comm, ← hh.2]; exact hu),
    (by rw [div_eq_mul_inv, ← hh.1]; exact hl)⟩

/-- The coefficient of the centered family is the physical signed
cutoff after undoing the spatial translation. -/
theorem localBlock_cutoffFamily_coeffOn {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (hγ : 0 < γ) (ν : {v : ℝ // 0 < v}) (ω : OmegaReg d γ)
    (m j : ℤ) (z : Vec d) (b : Bool) (x : Vec d) :
    let Q := originCube d j
    let ω' := Gauge.cutoffSampleOfOmegaReg hγ
      (Gauge.translateOmegaReg z (if b then Gauge.negateOmegaReg ω else ω))
    let a := coefficientCutoffTriadicCoeffFamily (cutoffABKModel P hP ν) m ω'
    let s : ℝ := if b then -1 else 1
    (a.coeffOn Q).toCoeffField (x - z) =
      ν.1 • (1 : Mat d) + s • cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ω) x ∧
      symmPart ((a.coeffOn Q).toCoeffField x) = scalarMatrix ν.1 := by
  intro Q ω' a s
  have he (y : Vec d) : (a.coeffOn Q).toCoeffField y =
      (coefficientCutoffCoeffOn (cutoffABKModel P hP ν) m ω' Q).toCoeffField y := rfl
  rw [he, he]
  obtain ⟨hp, hn, _, _⟩ := Radial.radial_cutoff_coeffs_translate P hP hγ ω ν z m j (x - z)
  obtain ⟨_, _, hs, ht⟩ := Radial.radial_cutoff_coeffs_translate P hP hγ ω ν z m j x
  rw [sub_add_cancel] at hp hn
  cases b
  · have eq : ω' = Gauge.cutoffSampleOfOmegaReg hγ (Gauge.translateOmegaReg z ω) := rfl
    rw [eq]
    exact ⟨by simpa only [scalarMatrix, s, Bool.false_eq_true, ite_false, one_smul] using hp, hs⟩
  · have eq : ω' = Gauge.cutoffSampleOfOmegaReg hγ (Gauge.translateOmegaReg z (Gauge.negateOmegaReg ω)) := rfl
    rw [eq]
    exact ⟨by simpa only [scalarMatrix, s, Bool.true_eq, ite_true, neg_one_smul, sub_eq_add_neg]
      using hn, ht⟩

/-- The radial comparison reads the root-pointwise family of the cutoff
coefficient. The family has the same defect as the original cutoff
family, since the two agree on every descendant of the root. -/
theorem localBlock_cutoffFamily_defect {d : ℕ} [NeZero d]
    (M : Algsuperdiff.Section3.ABKModel d) (m : ℤ) (ω : CutoffSample d)
    (Q : TriadicCube d) (σ : ℝ) :
    let a := coefficientCutoffTriadicCoeffFamily M m ω
    HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
      (Homogenization.Book.Ch03.ABK26.rootPointwiseCoeffFamily Q (a.coeffOn Q)) (scalarMatrix σ) =
    HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) a (scalarMatrix σ) := by
  intro a
  let b := Homogenization.Book.Ch03.ABK26.rootPointwiseCoeffFamily Q (a.coeffOn Q)
  apply Fixed.fixed_defect_eq_of_agree_on_root
  intro R hR
  have hroot := Homogenization.Book.Ch03.ABK26.rootPointwiseCoeffFamily_root_aeeq Q (a.coeffOn Q)
  have he : (b.coeffOn Q).toCoeffField =ᵐ[volume.restrict (openCubeSet R)] (a.coeffOn Q).toCoeffField :=
    (show (b.coeffOn Q).toCoeffField =ᵐ[volume.restrict (openCubeSet Q)] _ from hroot).filter_mono
      (ae_mono (Measure.restrict_mono_set _ hR))
  exact (b.restrictsTo_of_subset hR).trans (he.trans (a.restrictsTo_of_subset hR).symm)

end SpontaneousStochasticity.LocalBlock
