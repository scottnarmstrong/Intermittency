module

public import SpontaneousStochasticity.LocalBlock.GoodCutoffData
public import SpontaneousStochasticity.LocalBlock.ChildGood
public import SpontaneousStochasticity.Interfaces.Energy
import SpontaneousStochasticity.LocalBlock.CellPotentialRecentering
import SpontaneousStochasticity.LocalBlock.SignedViscous
import SpontaneousStochasticity.LocalBlock.DirichletAffineError
import all SpontaneousStochasticity.LocalBlock.PhysicalHarmonicComparison
import SpontaneousStochasticity.Dirmean.GlobalEnergy
import Homogenization.Book.Ch01.Theorems.NormScaling
import SpontaneousStochasticity.Energy.AverageMoment

/-! # Good-cell energy and affine error for the basis potentials -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization CoarseObservables
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Homogenization.Book.Ch03.ABK26
open ZeroTraceNegativeNorm FractionalNecas Interfaces.Dirmean
open scoped ENNReal

/-- On the good child, the energy of an affine-trace potential of unit
slope is at most (sqrt{40}) and its normalized error from the affine
datum is of order (delta). Both estimates hold for either sign. -/
theorem localBlock_goodBasisData (d : ℕ) (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (hγ : 0 < γ) (ν : {v : ℝ // 0 < v}) (ω : OmegaReg d γ)
      (m k : ℤ) (hk : 2 ≤ k) (z : Vec d) (b : Bool) (Creg δ : ℝ), 0 ≤ δ →
      let σ := effectiveDiffusivity P hP m ν
      let j := m + k + 2
      let U := openCube z ((3 : ℝ) ^ j)
      let A : CoeffField d := fun y => ν.1 • (1 : Mat d) +
        (if b then -1 else (1 : ℝ)) • cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ω) y
      ω.1 ∈ localBlock_childGood hP ν Creg δ 40 m k hk z →
      ∀ (e : Vec d) (w : H1Function U),
        ‖HilbertVec.ofVec e‖ = 1 → isDirichletCellPotential U A e w →
        Interfaces.Common.blockNormalizedEnergy ν.1 σ.1 U w.grad ≤ Real.sqrt 40 ∧
          (3 : ℝ) ^ (-(m + k)) * normalizedL2On U (fun x => w.toFun x - vecDot e x) ≤ C * δ := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, HC⟩ := localBlock_dirichletAffineError d hd
  refine ⟨9 * C.toReal * Real.sqrt 40, by positivity, ?_⟩
  intro γ cstar P hP hγ ν ω m k hk z b Creg δ hδ σ j U A hgood e w he hw
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.1
    (CutoffRegularity.localDepth_isCompact_closure j z)
  have hE : ω.1 ∈ localBlock_goodEllipticitySet U j z le_rfl m ν σ 40 := hgood.1.2
  have hD : ω.1 ∈ localBlock_goodDefectSet U j z le_rfl m ν σ δ := hgood.1.1
  let Q := originCube d j
  let M := cutoffABKModel P hP ν
  let ω' := Gauge.cutoffSampleOfOmegaReg hγ
    (Gauge.translateOmegaReg z (if b then Gauge.negateOmegaReg ω else ω))
  let a := coefficientCutoffTriadicCoeffFamily M m ω'
  let a₀ := a.coeffOn Q
  have hcoef (x : Vec d) : a₀.toCoeffField x = A (x + z) := by
    have hh := (localBlock_cutoffFamily_coeffOn hP hγ ν ω m j z b (x + z)).1
    rwa [add_sub_cancel_right] at hh
  have hsym (x : Vec d) : symmPart (a₀.toCoeffField x) = scalarMatrix ν.1 :=
    (localBlock_cutoffFamily_coeffOn hP hγ ν ω m j z b x).2
  obtain ⟨r, hr, hval, hgrad⟩ := localBlock_recenterCellPotential j z A e w hw
  have hr' : isDirichletCellPotential (openCubeSet Q) a₀.toCoeffField e r := by
    rw [show a₀.toCoeffField = fun x => A (x + z) from funext hcoef]
    exact hr
  have hq : (Book.Ch02.cubeDomain Q : Set (Vec d)) = openCubeSet Q :=
    Book.Ch02.cubeDomain_coe Q
  have hq0 : openCube (0 : Vec d) ((3 : ℝ) ^ j) = openCubeSet Q := by
    rw [openCube_eq_translateSet_originCube, translateSet_zero]
  let ωt := Gauge.translateOmegaReg z ω
  obtain ⟨_, L, ha₀⟩ := localBlock_signedCutoff_elliptic hγ ν ωt m j 0 b
  rw [hq0] at ha₀
  have ha : IsEllipticFieldOn ν.1 L (openCubeSet Q) a₀.toCoeffField := by
    have hh (x : Vec d) : ν.1 • (1 : Mat d) + (if b then -1 else (1 : ℝ)) •
        cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ωt) x = a₀.toCoeffField x := by
      rw [show ωt = Gauge.translateOmegaReg z ω from rfl, Gauge.cutoff_translate_omegaReg, hcoef]
    simpa only [hh] using ha₀
  have hΛ := (localBlock_goodEllipticity_cutoff hP hγ U j z le_rfl m ν ω 40 hE b).1
  have henergy := Dirmean.dirichlet_energy_le_coarse Q a hq ha (fun x _ => by exact hsym x) he hr'
  let D := Interfaces.Common.blockNormalizedEnergy ν.1 σ.1 U w.grad
  have hDtree : σ.1 * D ^ 2 = ν.1 * volumeAverage (openCubeSet Q) (fun x => vecNormSq (r.grad x)) := by
    rw [show σ.1 * D ^ 2 = _ from Dirmean.dirichlet_blockEnergy_sq ν.2.le σ.2 w]
    congr 1
    let f : Vec d → ℝ := fun x => vecNormSq (w.grad x)
    change volumeAverage U f = _
    calc
      _ = volumeAverage (translateSet z (openCubeSet Q)) f :=
        congrArg (fun T => volumeAverage T f) (openCube_eq_translateSet_originCube z j)
      _ = volumeAverage (openCubeSet Q) (fun x => f (x + z)) :=
        Homogenization.Book.Ch01.volumeAverage_translateSet_eq_comp_addRight z (openCubeSet Q) f
      _ = _ := by simp only [f, hgrad]
  have hDs : D ^ 2 ≤ 40 := by
    have hΛ' := (div_le_iff₀ σ.2).mp hΛ
    apply le_of_mul_le_mul_left _ σ.2
    rw [hDtree]
    exact henergy.trans (hΛ'.trans_eq (mul_comm _ _))
  have hDn : D ≤ Real.sqrt 40 := le_of_sq_le_sq
    (hDs.trans_eq (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 40)).symm) (Real.sqrt_nonneg _)
  refine ⟨hDn, ?_⟩
  have hdef := (localBlock_cutoffFamily_defect M m ω' Q σ.1).trans_le
    (localBlock_goodDefect_cutoff hP hγ U j z le_rfl m ν ω δ hD b)
  obtain ⟨⟨l, hl, hlg, htrace⟩, hweak⟩ := hr'
  have hRad := HC j a₀ ν.1 σ.1 ν.2 σ.2 (Filter.Eventually.of_forall hsym)
    r l e hweak hlg htrace δ hdef
  have hg (x : Vec d) :
      ((w.castDomain (openCube_eq_translateSet_originCube z j)).untranslate z).grad x = r.grad x := by
    rw [hgrad, H1Function.untranslate_grad, H1Function.grad_castDomain]
  have hRadE := localBlock_centeredGradientNorm j z w ν.2 σ.2
  simp only [hg] at hRadE
  rw [hRadE] at hRad
  let f := fun x => w.toFun x - vecDot e x
  have hRight (x : Vec d) : r.toFun x - l.toFun x = f (x + z) := by
    rw [hval, hl]
    simp only [f, vecDot_add_right]
    ring
  have hmem : MemLp f 2 (necasCubeMeasure z ((3 : ℝ) ^ j)) := by
    obtain ⟨l₀, hl₀, _, _⟩ := hw.1
    have hf : f = w.toFun - l₀.toFun := by funext x; simp only [f, Pi.sub_apply, hl₀]
    rw [hf, necas_cube_measure_eq_restrict z (by positivity)]
    exact (w.memL2.sub l₀.memL2).smul_measure ENNReal.ofReal_ne_top
  simp_rw [hRight] at hRad
  have hnorm := Energy.block_normalizedL2On_eq_eLpNorm z (by positivity : 0 < (3 : ℝ) ^ j) hmem
  simp only [Real.norm_eq_abs, normalizedL2On, sq_abs] at hnorm
  have hmap := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞)) hmem.aestronglyMeasurable
    (measurePreserving_add_openCube z j)
  change eLpNorm (fun x => f (x + z)) 2 (normalizedCubeMeasure Q) = _ at hmap
  rw [hmap, ← hnorm,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)] at hRad
  have hRad' := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC.ne
    ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) hRad
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hδ, ENNReal.toReal_ofReal] at hRad'
  · have hs : (3 : ℝ) ^ (-(m + k)) = 9 * ((3 : ℝ) ^ j)⁻¹ := by
      rw [← zpow_neg]
      calc
        _ = (3 : ℝ) ^ (2 + -j) := by congr 1; dsimp only [j]; omega
        _ = _ := by rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]; norm_num
    rw [hs, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hRad' (by norm_num)).trans ?_
    have h := mul_le_mul_of_nonneg_left hDn (mul_nonneg (ENNReal.toReal_nonneg (a := C)) hδ)
    nlinarith only [h]
  · exact mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)

end SpontaneousStochasticity.LocalBlock
