module

public import SpontaneousStochasticity.Cellprob.CompactDefect
public import SpontaneousStochasticity.CoarseObservables.Annealed
public import SpontaneousStochasticity.CoarseObservables.LocalCutoff
public import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import all SpontaneousStochasticity.Cellprob.CompactDefect
import SpontaneousStochasticity.CoarseObservables.CutoffAgreement
import SpontaneousStochasticity.CoarseObservables.LocalCutoffProperties
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import all SpontaneousStochasticity.CoarseObservables.UnboundedSkewContinuity

/-! # Parent-window versions of the good-cell coarse tests -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization CoarseObservables Cellprob
open Homogenization.Book.Ch02
open Algsuperdiff.Section3
open ZeroTraceNegativeNorm (openCube_eq_translateSet_originCube)
open scoped Matrix.Norms.Elementwise

private theorem localBlock_translate_mem_closure {d : ℕ} (W : Set (Vec d))
    (j : ℤ) (z : Vec d) (hW : openCube z ((3 : ℝ) ^ j) ⊆ W)
    (x : closure (openCubeSet (originCube d j))) : x.1 + z ∈ closure W := by
  have he : x.1 + z ∈ (Homeomorph.addRight z) '' closure (openCubeSet (originCube d j)) :=
    ⟨x.1, x.2, rfl⟩
  rw [(Homeomorph.addRight z).image_closure] at he
  apply closure_mono _ he
  rintro _ ⟨y, hy, rfl⟩
  apply hW
  rw [openCube_eq_translateSet_originCube, mem_translateSet_iff_sub_mem]
  change y + z - z ∈ openCubeSet (originCube d j)
  rwa [add_sub_cancel_right]

private noncomputable def localBlock_closureTranslation {d : ℕ} (W : Set (Vec d))
    (j : ℤ) (z : Vec d) (hW : openCube z ((3 : ℝ) ^ j) ⊆ W) :
    C(closure (openCubeSet (originCube d j)), closure W) :=
  ⟨fun x => ⟨x.1 + z, localBlock_translate_mem_closure W j z hW x⟩,
    ((continuous_subtype_val : Continuous (Subtype.val :
      closure (openCubeSet (originCube d j)) → Vec d)).add continuous_const).subtype_mk _⟩

/-- The signed tested coefficient is formed by restricting the raw parent
cutoff and translating to the coordinates of the test cube. This
construction is defined at every sample. -/
noncomputable def localBlock_parentSkew {d : ℕ} (W : Set (Vec d)) [CompactSpace (closure W)]
    (j : ℤ) (z : Vec d) (hW : openCube z ((3 : ℝ) ^ j) ⊆ W)
    (m : ℤ) (adjoint : Bool) (ω : ShellSequence d) : CellCompactSkew (originCube d j) :=
  let f := (localCutoff W m ω).comp (localBlock_closureTranslation W j z hW)
  ⟨if adjoint then -f else f, fun x => by
    have hh := localCutoff_skew W m ω (localBlock_closureTranslation W j z hW x)
    cases adjoint
    · exact hh
    · change matTranspose (-f x) = -(-f x)
      rw [show matTranspose (-f x) = -(matTranspose (f x)) from Matrix.transpose_neg _]
      exact congrArg Neg.neg hh⟩

/-- The restricted parent coefficient is measurable in the raw
lower-shell sigma algebra on the parent. -/
theorem localBlock_parentSkew_measurable {d : ℕ} (W : Set (Vec d)) [CompactSpace (closure W)]
    (hne : W.Nonempty) (j : ℤ) (z : Vec d) (hW : openCube z ((3 : ℝ) ^ j) ⊆ W)
    (m : ℤ) (adjoint : Bool) :
    @Measurable _ _ (Shell.lowerSigma m W) _
      (localBlock_parentSkew W j z hW m adjoint) := by
  let : MeasurableSpace (ShellSequence d) := Shell.lowerSigma m W
  have hf := (ContinuousMap.continuous_precomp (localBlock_closureTranslation W j z hW)).measurable.comp
    (measurable_localCutoff hne m)
  apply Measurable.subtype_mk
  cases adjoint
  · exact hf
  · exact hf.neg

private theorem localBlock_continuous_cellCompactSkewLp {d : ℕ} (Q : TriadicCube d)
    [CompactSpace (closure (openCubeSet Q))]
    [IsFiniteMeasure (volumeMeasureOn (openCubeSet Q))] :
    Continuous (cellCompactSkewLp Q) :=
  ((cellLpFromCompact Q).continuous.comp continuous_subtype_val).subtype_mk
    (fun u => (cellCompactSkewLp Q u).2)


private theorem localBlock_continuous_defect {d : ℕ} [NeZero d] (Q : TriadicCube d)
    [CompactSpace (closure (openCubeSet Q))]
    [IsFiniteMeasure (volumeMeasureOn (openCubeSet Q))]
    (ν σ : {r : ℝ // 0 < r}) :
    Continuous (fun k : CellCompactSkew Q => HomogenizationErrorOnCube Q (1 / 32)
      .infinity (.finite 2) (cellCompactCoeffFamily Q ν k) (scalarMatrix σ.1)) := by
  exact ((continuous_cutoffLinfFull_multiscale Q ν (by norm_num : (0 : ℝ) < 1 / 32)
    (scalarMatrix σ.1) .infinity (.finite 2) (by trivial)
    (by norm_num [MultiscaleExponent.IsAdmissible])).2.2).comp
      (localBlock_continuous_cellCompactSkewLp Q)

private theorem localBlock_continuous_lower {d : ℕ} [NeZero d] (Q : TriadicCube d)
    [CompactSpace (closure (openCubeSet Q))]
    [IsFiniteMeasure (volumeMeasureOn (openCubeSet Q))]
    (ν : {r : ℝ // 0 < r}) :
    Continuous (fun k : CellCompactSkew Q => lambdaSq Q (1 / 32) (.finite 1)
      (cellCompactCoeffFamily Q ν k)) := by
  exact ((continuous_cutoffLinfFull_multiscale Q ν (by norm_num : (0 : ℝ) < 1 / 32)
    (scalarMatrix 1) .infinity (.finite 1) (by trivial)
    (by norm_num [MultiscaleExponent.IsAdmissible])).2.1).comp
      (localBlock_continuous_cellCompactSkewLp Q)

private theorem localBlock_continuous_upper {d : ℕ} [NeZero d] (Q : TriadicCube d)
    [CompactSpace (closure (openCubeSet Q))]
    [IsFiniteMeasure (volumeMeasureOn (openCubeSet Q))]
    (ν : {r : ℝ // 0 < r}) :
    Continuous (fun k : CellCompactSkew Q => LambdaSq Q (1 / 32) (.finite 1)
      (cellCompactCoeffFamily Q ν k)) := by
  exact ((continuous_cutoffLinfFull_multiscale Q ν (by norm_num : (0 : ℝ) < 1 / 32)
    (scalarMatrix 1) .infinity (.finite 1) (by trivial)
    (by norm_num [MultiscaleExponent.IsAdmissible])).1).comp
      (localBlock_continuous_cellCompactSkewLp Q)

/-- The defect and the two normalized ellipticities used in
`sections/05-contraction.tex:474–478` all have versions measurable in the
raw lower-shell sigma algebra on the parent window. -/
theorem localBlock_parentCoarseTests_measurable {d : ℕ} [NeZero d]
    (W : Set (Vec d)) [CompactSpace (closure W)] (hne : W.Nonempty)
    (j : ℤ) (z : Vec d) (hW : openCube z ((3 : ℝ) ^ j) ⊆ W)
    (m : ℤ) (adjoint : Bool) (ν σ : {r : ℝ // 0 < r}) :
    let Q := originCube d j
    letI : CompactSpace (closure (openCubeSet Q)) :=
      isCompact_iff_compactSpace.1 (cutoff_isCompact_closure_openCubeSet Q)
    letI : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
      (isBoundedDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
    let a := fun ω => cellCompactCoeffFamily Q ν (localBlock_parentSkew W j z hW m adjoint ω)
    let E := fun ω => HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
      (a ω) (scalarMatrix σ.1)
    let L := fun ω => σ.1 * (lambdaSq Q (1 / 32) (.finite 1) (a ω))⁻¹
    let U := fun ω => σ.1⁻¹ * LambdaSq Q (1 / 32) (.finite 1) (a ω)
    @Measurable _ ℝ (Shell.lowerSigma m W) _ E ∧
      @Measurable _ ℝ (Shell.lowerSigma m W) _ L ∧ @Measurable _ ℝ (Shell.lowerSigma m W) _ U := by
  intro Q a E L U
  let : CompactSpace (closure (openCubeSet Q)) :=
    isCompact_iff_compactSpace.1 (cutoff_isCompact_closure_openCubeSet Q)
  let : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
    (isBoundedDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  have hm := localBlock_parentSkew_measurable W hne j z hW m adjoint
  let : MeasurableSpace (ShellSequence d) := Shell.lowerSigma m W
  refine ⟨?_, ?_, ?_⟩
  · exact (localBlock_continuous_defect Q ν σ).measurable.comp hm
  · exact measurable_const.mul ((localBlock_continuous_lower Q ν).measurable.comp hm).inv
  · exact measurable_const.mul ((localBlock_continuous_upper Q ν).measurable.comp hm)

/-- On a regular sample, the parent cutoff agrees on the test cube
with the corresponding signed global cutoff. -/
theorem localBlock_parentSkew_apply_omegaReg {d : ℕ} {gamma : ℝ} (hg : 0 < gamma)
    (W : Set (Vec d)) [CompactSpace (closure W)]
    (j : ℤ) (z : Vec d) (hW : openCube z ((3 : ℝ) ^ j) ⊆ W)
    (m : ℤ) (adjoint : Bool) (ω : OmegaReg d gamma)
    (x : closure (openCubeSet (originCube d j))) :
    (localBlock_parentSkew W j z hW m adjoint ω.1).1 x =
      Cutoff.cutoff m (Gauge.cutoffSampleOfOmegaReg hg (Gauge.translateOmegaReg z
        (if adjoint then Gauge.negateOmegaReg ω else ω))) x.1 := by
  let T := localBlock_closureTranslation W j z hW
  have he : localCutoff W m ω.1 (T x) =
      Cutoff.cutoff m (Gauge.cutoffSampleOfOmegaReg hg ω) (x.1 + z) :=
    localCutoff_eq_abk_cutoff W m (Gauge.cutoffSampleOfOmegaReg hg ω) (T x)
  cases adjoint
  · change localCutoff W m ω.1 (T x) = _
    rw [he]
    rw [show (if false then Gauge.negateOmegaReg ω else ω) = ω from rfl,
      Gauge.cutoff_translate_omegaReg]
  · change -localCutoff W m ω.1 (T x) = _
    rw [he]
    rw [show (if true then Gauge.negateOmegaReg ω else ω) = Gauge.negateOmegaReg ω from rfl,
      Gauge.cutoff_translate_omegaReg, Gauge.cutoff_negate_omegaReg]

/-- On the regularity event, the parent-local tests have the same values
as the original global-cutoff tests on the translated test cube. -/
theorem localBlock_parentCoarseTests_agree {d : ℕ} [NeZero d] {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (hg : 0 < gamma) (W : Set (Vec d)) [CompactSpace (closure W)]
    (j : ℤ) (z : Vec d) (hW : openCube z ((3 : ℝ) ^ j) ⊆ W)
    (m : ℤ) (adjoint : Bool) (ν : {r : ℝ // 0 < r}) (ω : OmegaReg d gamma) :
    let Q := originCube d j
    letI : CompactSpace (closure (openCubeSet Q)) :=
      isCompact_iff_compactSpace.1 (cutoff_isCompact_closure_openCubeSet Q)
    letI : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
      (isBoundedDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
    let a := cellCompactCoeffFamily Q ν (localBlock_parentSkew W j z hW m adjoint ω.1)
    let ω' := Gauge.cutoffSampleOfOmegaReg hg
      (Gauge.translateOmegaReg z (if adjoint then Gauge.negateOmegaReg ω else ω))
    let b := Cutoff.coefficientCutoffTriadicCoeffFamily (cutoffABKModel P hP ν) m ω'
    let σ := effectiveDiffusivity P hP m ν
    HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) a (scalarMatrix σ.1) =
      HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) b (scalarMatrix σ.1) ∧
    lambdaSq Q (1 / 32) (.finite 1) a = lambdaSq Q (1 / 32) (.finite 1) b ∧
    LambdaSq Q (1 / 32) (.finite 1) a = LambdaSq Q (1 / 32) (.finite 1) b := by
  intro Q a ω' b σ
  let : CompactSpace (closure (openCubeSet Q)) :=
    isCompact_iff_compactSpace.1 (cutoff_isCompact_closure_openCubeSet Q)
  let : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
    (isBoundedDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  have hs (R : TriadicCube d) (hR : openCubeSet R ⊆ openCubeSet Q) :
      CoeffOn.AEEq (a.coeffOn R) (b.coeffOn R) := by
    have ha := cellCompactCoeffFamily_ae_eq_descendant Q ν
      (localBlock_parentSkew W j z hW m adjoint ω.1) (Cutoff.cutoff m ω')
      (localBlock_parentSkew_apply_omegaReg hg W j z hW m adjoint ω) hR
    have hb := Cutoff.coefficientCutoffTriadicCoeffFamily_coeffOn_aeeq
      (cutoffABKModel P hP ν) m ω' R
    refine ha.trans ?_
    exact ((hb.trans (Filter.Eventually.of_forall fun x => by
      rw [Cutoff.coefficientCutoffCoeffOn_toCoeffField, Cutoff.coefficientCutoff_apply])).symm)
  obtain ⟨hu, hl, _⟩ := cutoff_multiscale_eq_of_descendant_aeeq Q a b hs
    (1 / 32) .infinity (.finite 1) (scalarMatrix σ.1)
  exact ⟨(cutoff_multiscale_eq_of_descendant_aeeq Q a b hs
    (1 / 32) .infinity (.finite 2) (scalarMatrix σ.1)).2.2, hl, hu⟩

end SpontaneousStochasticity.LocalBlock
